import GaloisUtv.Sats1

/-!
# Sats 2: hindret är en egenskap hos grafen

`GALOIS_UTVIDGNING.md`, Sats 2. Dragen bestäms kombinatoriskt. Vi formaliserar det så här.

* `Net.skel G`: nätet utan konduktanser (noder, kanter, förskjutningar).
* `PMove S`: dragen i 10.1 i vanlig form, för godtyckliga reella konduktanser, med delningsval i `S`:
  omordning, vändning av en kant, omnumrering av noder, parallellreduktion och -delning,
  tillägg och borttagning av kontraktibla öglor, död gren (borttagning och tillägg av en nod av
  grad 1), serie (borttagning av en nod av grad 2) och seriedelning, Y→Δ och Δ→Y.
  Stjärna→maska med `m` armar ger maskan med en kant `c_i c_j / S` för varje par `i < j`.
* `PMove.det_hyp`, `PMove.field_hyp`: varje drag multiplicerar `det Δ` med en konstant `≠ 0` och
  håller konduktanserna i `F` (om delningsvalen ligger i `F`).
* `PMove.transport` (**kärnan i Sats 2**): om `G → G'` är ett drag och `H` har samma skelett som `G`
  och positiva konduktanser i `F`, så finns ett drag `H → H'` (med delningsval i `F`) där `H'` har
  samma skelett som `G'` och positiva konduktanser i `F`. Samma sak för torusbyten.
* `sats2`: om ett nät `H₀` med positiva konduktanser i `F` är hindrat, så når inget nät `G₀` med
  samma skelett och **godtyckliga** reella konduktanser ett minimalt nät, med några delningsval,
  givet att minimalitet bara beror på skelettet.
-/

noncomputable section

open LP2 StarMesh

/-- Kanten utan konduktans. -/
def Edge.sk {n : ℕ} (e : Edge n ℝ) : Edge n Unit := ⟨e.src, e.tgt, e.shift, ()⟩

/-- **Skelettet**: nätet utan konduktanser. -/
def Net.skel (G : Net ℝ) : Net Unit := ⟨G.n, G.edges.map Edge.sk⟩

namespace GaloisUtv

/-- Kant i maskan i vanlig form (en kant per oordnat par). -/
def ordEdge {n : ℕ} (S : ℝ) (a b : StarArm n ℝ) : Edge n ℝ :=
  ⟨a.tgt, b.tgt, b.shift - a.shift, a.cond * b.cond / S⟩

/-- Serie: maskan av en stjärna med två armar. -/
def mesh2 {n : ℕ} (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) : Net ℝ :=
  ⟨n, rest ++ [ordEdge (a.cond + b.cond) a b]⟩

/-- Y→Δ: maskan av en stjärna med tre armar. -/
def mesh3 {n : ℕ} (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ) : Net ℝ :=
  ⟨n, rest ++ [ordEdge (a.cond + b.cond + c.cond) a b, ordEdge (a.cond + b.cond + c.cond) a c,
    ordEdge (a.cond + b.cond + c.cond) b c]⟩

/-- Dragen i 10.1 i vanlig form, med delningsval i `S`. -/
inductive PMove (S : Set ℝ) : Net ℝ → Net ℝ → Prop
  | perm (n : ℕ) (E E' : List (Edge n ℝ)) (h : E.Perm E') : PMove S ⟨n, E⟩ ⟨n, E'⟩
  | rev (n : ℕ) (e : Edge n ℝ) (rest : List (Edge n ℝ)) : PMove S ⟨n, e :: rest⟩ ⟨n, e.rev :: rest⟩
  | relabel (n : ℕ) (σ : Equiv.Perm (Fin n)) (E : List (Edge n ℝ)) :
      PMove S ⟨n, E⟩ ⟨n, E.map (Edge.relabel σ)⟩
  | parallel (n : ℕ) (u v : Fin n) (s : ℤ × ℤ) (c₁ c₂ : ℝ) (rest : List (Edge n ℝ)) :
      PMove S ⟨n, ⟨u, v, s, c₁⟩ :: ⟨u, v, s, c₂⟩ :: rest⟩ ⟨n, ⟨u, v, s, c₁ + c₂⟩ :: rest⟩
  | parallelSplit (n : ℕ) (u v : Fin n) (s : ℤ × ℤ) (c c₁ c₂ : ℝ) (rest : List (Edge n ℝ))
      (hc : c₁ + c₂ = c) (h1 : c₁ ∈ S) (h2 : c₂ ∈ S) :
      PMove S ⟨n, ⟨u, v, s, c⟩ :: rest⟩ ⟨n, ⟨u, v, s, c₁⟩ :: ⟨u, v, s, c₂⟩ :: rest⟩
  | addLoop (n : ℕ) (u : Fin n) (c : ℝ) (hc : c ∈ S) (E : List (Edge n ℝ)) :
      PMove S ⟨n, E⟩ ⟨n, ⟨u, u, 0, c⟩ :: E⟩
  | removeLoop (n : ℕ) (u : Fin n) (c : ℝ) (E : List (Edge n ℝ)) :
      PMove S ⟨n, ⟨u, u, 0, c⟩ :: E⟩ ⟨n, E⟩
  /-- Död gren: en nod av grad 1 tas bort. -/
  | star1 (n : ℕ) (rest : List (Edge n ℝ)) (a : StarArm n ℝ) (ha : a.cond ≠ 0) :
      PMove S (starNet rest ![a]) ⟨n, rest⟩
  | unstar1 (n : ℕ) (rest : List (Edge n ℝ)) (a : StarArm n ℝ) (ha : a.cond ≠ 0) (haS : a.cond ∈ S) :
      PMove S ⟨n, rest⟩ (starNet rest ![a])
  /-- Serie: en nod av grad 2 tas bort. -/
  | star2 (n : ℕ) (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) (hS : a.cond + b.cond ≠ 0) :
      PMove S (starNet rest ![a, b]) (mesh2 rest a b)
  | unstar2 (n : ℕ) (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) (hS : a.cond + b.cond ≠ 0)
      (haS : a.cond ∈ S) (hbS : b.cond ∈ S) :
      PMove S (mesh2 rest a b) (starNet rest ![a, b])
  /-- Y→Δ. -/
  | star3 (n : ℕ) (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ)
      (hS : a.cond + b.cond + c.cond ≠ 0) :
      PMove S (starNet rest ![a, b, c]) (mesh3 rest a b c)
  /-- Δ→Y. -/
  | unstar3 (n : ℕ) (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ)
      (hS : a.cond + b.cond + c.cond ≠ 0) (haS : a.cond ∈ S) (hbS : b.cond ∈ S) (hcS : c.cond ∈ S) :
      PMove S (mesh3 rest a b c) (starNet rest ![a, b, c])

/-! ## `det Δ` för maskorna -/

section mesh
variable {n : ℕ}

lemma lap_meshEdge_self (S : ℝ) (a : StarArm n ℝ) (i j : Fin n) : (meshEdge S a a).lap i j = 0 := by
  have : meshEdge S a a = ⟨a.tgt, a.tgt, 0, a.cond * a.cond / (2 * S)⟩ := by
    simp [meshEdge]
  rw [this, Edge.lap_loop0]

lemma lap_meshEdge_swap (S : ℝ) (a b : StarArm n ℝ) (i j : Fin n) :
    (meshEdge S b a).lap i j = (meshEdge S a b).lap i j := by
  have : meshEdge S b a = (meshEdge S a b).rev := by
    simp [meshEdge, Edge.rev, mul_comm]
  rw [this, Edge.lap_rev]

lemma lap_meshEdge_two (S : ℝ) (a b : StarArm n ℝ) (i j : Fin n) :
    (meshEdge S a b).lap i j + (meshEdge S a b).lap i j = (ordEdge S a b).lap i j := by
  have h : (ordEdge S a b) = ⟨a.tgt, b.tgt, b.shift - a.shift,
      a.cond * b.cond / (2 * S) + a.cond * b.cond / (2 * S)⟩ := by
    simp only [ordEdge, Edge.mk.injEq, true_and]; ring
  rw [h, Edge.lap_add]; rfl

lemma mesh_lap_sum {m : ℕ} (rest : List (Edge n ℝ)) (arms : Fin m → StarArm n ℝ) (i j : Fin n) :
    ((meshNet rest arms).edges.map fun e => e.lap i j).sum =
      (rest.map fun e => e.lap i j).sum +
        ∑ x : Fin m, ∑ y : Fin m, (meshEdge (armSum arms) (arms x) (arms y)).lap i j := by
  simp only [meshNet, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

lemma specPoly_mesh1 (rest : List (Edge n ℝ)) (a : StarArm n ℝ) :
    (meshNet rest ![a]).specPoly = (Net.mk n rest).specPoly := by
  show (Net.mk n _).specPoly = _
  refine laplacian_eq_of_lap fun i j => ?_
  have := mesh_lap_sum rest ![a] i j
  simp only [meshNet] at this
  rw [this]
  simp [lap_meshEdge_self]

lemma specPoly_mesh2 (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) :
    (meshNet rest ![a, b]).specPoly = (mesh2 rest a b).specPoly := by
  show (Net.mk n _).specPoly = (Net.mk n _).specPoly
  refine laplacian_eq_of_lap fun i j => ?_
  have := mesh_lap_sum rest ![a, b] i j
  simp only [meshNet] at this
  rw [this]
  have hS : armSum ![a, b] = a.cond + b.cond := by simp [armSum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hS,
    lap_meshEdge_self, lap_meshEdge_swap _ a b, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  rw [← lap_meshEdge_two]; ring

lemma specPoly_mesh3 (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ) :
    (meshNet rest ![a, b, c]).specPoly = (mesh3 rest a b c).specPoly := by
  show (Net.mk n _).specPoly = (Net.mk n _).specPoly
  refine laplacian_eq_of_lap fun i j => ?_
  have := mesh_lap_sum rest ![a, b, c] i j
  simp only [meshNet] at this
  rw [this]
  have hS : armSum ![a, b, c] = a.cond + b.cond + c.cond := by
    simp [armSum, Fin.sum_univ_three, add_assoc]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, hS,
    lap_meshEdge_self, lap_meshEdge_swap _ a b, lap_meshEdge_swap _ a c, lap_meshEdge_swap _ b c,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [← lap_meshEdge_two, ← lap_meshEdge_two, ← lap_meshEdge_two]; ring

end mesh

/-! ## `det Δ` och kroppen -/

theorem PMove.det_hyp {S : Set ℝ} {G G' : Net ℝ} (h : PMove S G G') :
    ∃ c : ℝ, c ≠ 0 ∧ G'.specPoly = C c * G.specPoly := by
  cases h with
  | perm n E E' hp => exact (LocalMove.elem (F := ⊤) (ElemMove.perm n E E' hp)).det_hyp
  | rev n e rest => exact (LocalMove.rev (F := ⊤) n e rest).det_hyp
  | relabel n σ E => exact (LocalMove.relabel (F := ⊤) n σ E).det_hyp
  | parallel n u v s c₁ c₂ rest =>
    exact (LocalMove.elem (F := ⊤) (ElemMove.parallel n u v s c₁ c₂ rest)).det_hyp
  | parallelSplit n u v s c c₁ c₂ rest hc _ _ =>
    subst hc
    exact (LocalMove.elem (F := ⊤) (ElemMove.parallelSplit n u v s c₁ c₂ rest trivial)).det_hyp
  | addLoop n u c _ E => exact (LocalMove.addLoop (F := ⊤) n u c trivial E).det_hyp
  | removeLoop n u c E => exact (LocalMove.removeLoop (F := ⊤) n u c E).det_hyp
  | star1 n rest a ha =>
    have hS : armSum ![a] ≠ 0 := by simpa [armSum] using ha
    refine ⟨(armSum ![a])⁻¹, inv_ne_zero hS, ?_⟩
    rw [specPoly_star rest ![a] hS two_ne_zero, specPoly_mesh1, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hS, map_one, one_mul]
  | unstar1 n rest a ha _ =>
    have hS : armSum ![a] ≠ 0 := by simpa [armSum] using ha
    exact ⟨armSum ![a], hS, by rw [specPoly_star rest ![a] hS two_ne_zero, specPoly_mesh1]⟩
  | star2 n rest a b hS =>
    have hS' : armSum ![a, b] ≠ 0 := by simpa [armSum, Fin.sum_univ_two] using hS
    refine ⟨(armSum ![a, b])⁻¹, inv_ne_zero hS', ?_⟩
    rw [specPoly_star rest ![a, b] hS' two_ne_zero, specPoly_mesh2, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hS', map_one, one_mul]
  | unstar2 n rest a b hS _ _ =>
    have hS' : armSum ![a, b] ≠ 0 := by simpa [armSum, Fin.sum_univ_two] using hS
    exact ⟨armSum ![a, b], hS', by rw [specPoly_star rest ![a, b] hS' two_ne_zero, specPoly_mesh2]⟩
  | star3 n rest a b c hS =>
    have hS' : armSum ![a, b, c] ≠ 0 := by simpa [armSum, Fin.sum_univ_three, add_assoc] using hS
    refine ⟨(armSum ![a, b, c])⁻¹, inv_ne_zero hS', ?_⟩
    rw [specPoly_star rest ![a, b, c] hS' two_ne_zero, specPoly_mesh3, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hS', map_one, one_mul]
  | unstar3 n rest a b c hS _ _ _ =>
    have hS' : armSum ![a, b, c] ≠ 0 := by simpa [armSum, Fin.sum_univ_three, add_assoc] using hS
    exact ⟨armSum ![a, b, c], hS',
      by rw [specPoly_star rest ![a, b, c] hS' two_ne_zero, specPoly_mesh3]⟩

lemma inF_of_mem {F : Subfield ℝ} {n : ℕ} {E : List (Edge n ℝ)} (h : ∀ e ∈ E, e.cond ∈ F) :
    InF F ⟨n, E⟩ := h

lemma starNet_inF (F : Subfield ℝ) {n m : ℕ} {rest : List (Edge n ℝ)} {arms : Fin m → StarArm n ℝ} :
    InF F (starNet rest arms) ↔ InF F ⟨n, rest⟩ ∧ ∀ i, (arms i).cond ∈ F :=
  mem_starNet

lemma ordEdge_mem (F : Subfield ℝ) {n : ℕ} {S : ℝ} {a b : StarArm n ℝ} (hS : S ∈ F) (ha : a.cond ∈ F)
    (hb : b.cond ∈ F) : (ordEdge S a b).cond ∈ F :=
  F.div_mem (F.mul_mem ha hb) hS

theorem PMove.field_hyp (F : Subfield ℝ) {G G' : Net ℝ} (h : PMove F G G') :
    InF F G → InF F G' := by
  intro hG
  cases h with
  | perm n E E' hp => exact (LocalMove.elem (ElemMove.perm n E E' hp)).field_hyp F hG
  | rev n e rest => exact (LocalMove.rev n e rest).field_hyp F hG
  | relabel n σ E => exact (LocalMove.relabel n σ E).field_hyp F hG
  | parallel n u v s c₁ c₂ rest =>
    exact (LocalMove.elem (ElemMove.parallel n u v s c₁ c₂ rest)).field_hyp F hG
  | parallelSplit n u v s c c₁ c₂ rest hc h1 h2 =>
    refine inF_of_mem fun e he => ?_
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact h1
    · exact h2
    · exact hG e (List.mem_cons_of_mem _ he)
  | addLoop n u c hc E => exact (LocalMove.addLoop n u c hc E).field_hyp F hG
  | removeLoop n u c E => exact (LocalMove.removeLoop n u c E).field_hyp F hG
  | star1 n rest a ha => exact ((starNet_inF F).1 hG).1
  | unstar1 n rest a ha haS =>
    refine (starNet_inF F).2 ⟨hG, fun i => ?_⟩
    fin_cases i; exact haS
  | star2 n rest a b hS =>
    obtain ⟨h1, h2⟩ := (starNet_inF F).1 hG
    have ha : a.cond ∈ F := by simpa using h2 0
    have hb : b.cond ∈ F := by simpa using h2 1
    refine inF_of_mem fun e he => ?_
    simp only [mesh2, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h1 e he
    · exact ordEdge_mem F (F.add_mem ha hb) ha hb
  | unstar2 n rest a b hS haS hbS =>
    refine (starNet_inF F).2 ⟨fun e he => hG e (List.mem_append_left _ he), fun i => ?_⟩
    fin_cases i
    · exact haS
    · exact hbS
  | star3 n rest a b c hS =>
    obtain ⟨h1, h2⟩ := (starNet_inF F).1 hG
    have ha : a.cond ∈ F := by simpa using h2 0
    have hb : b.cond ∈ F := by simpa using h2 1
    have hc : c.cond ∈ F := by simpa using h2 2
    have hSF : a.cond + b.cond + c.cond ∈ F := F.add_mem (F.add_mem ha hb) hc
    refine inF_of_mem fun e he => ?_
    simp only [mesh3, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with he | rfl | rfl | rfl
    · exact h1 e he
    · exact ordEdge_mem F hSF ha hb
    · exact ordEdge_mem F hSF ha hc
    · exact ordEdge_mem F hSF hb hc
  | unstar3 n rest a b c hS haS hbS hcS =>
    refine (starNet_inF F).2 ⟨fun e he => hG e (List.mem_append_left _ he), fun i => ?_⟩
    fin_cases i
    · exact haS
    · exact hbS
    · exact hcS

/-! ## Skelett: hjälplemman -/

section skel
variable {n : ℕ}

/-- Positiva konduktanser i `F`. -/
def Pos (F : Subfield ℝ) (G : Net ℝ) : Prop := ∀ e ∈ G.edges, 0 < e.cond ∧ e.cond ∈ F

lemma pos_of_mem {F : Subfield ℝ} {E : List (Edge n ℝ)} (h : ∀ e ∈ E, 0 < e.cond ∧ e.cond ∈ F) :
    Pos F ⟨n, E⟩ := h

lemma Edge.eq_of_sk {x : Edge n ℝ} {u v : Fin n} {s : ℤ × ℤ} {c : ℝ}
    (h : x.sk = (⟨u, v, s, c⟩ : Edge n ℝ).sk) : x = ⟨u, v, s, x.cond⟩ := by
  obtain ⟨xu, xv, xs, xc⟩ := x
  simp only [Edge.sk, Edge.mk.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

lemma skel_eq_mk {H : Net ℝ} {L : List (Edge n Unit)} (h : H.skel = ⟨n, L⟩) :
    ∃ E : List (Edge n ℝ), H = ⟨n, E⟩ ∧ E.map Edge.sk = L := by
  obtain ⟨n', E⟩ := H
  simp only [Net.skel, Net.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨E, rfl, eq_of_heq h⟩

lemma mk_skel (E : List (Edge n ℝ)) : (Net.mk n E).skel = ⟨n, E.map Edge.sk⟩ := rfl

lemma map_eq_cons_sk {E : List (Edge n ℝ)} {e : Edge n ℝ} {R : List (Edge n ℝ)}
    (h : E.map Edge.sk = (e :: R).map Edge.sk) :
    ∃ x E', E = x :: E' ∧ x.sk = e.sk ∧ E'.map Edge.sk = R.map Edge.sk := by
  rw [List.map_cons] at h
  obtain ⟨x, E', rfl, hx, hE'⟩ := List.map_eq_cons_iff.1 h
  exact ⟨x, E', rfl, hx, hE'⟩

lemma perm_lift {α β : Type*} (f : α → β) {l₁ l₂ : List β} (hp : l₁.Perm l₂) :
    ∀ l : List α, l.map f = l₁ → ∃ l', l.Perm l' ∧ l'.map f = l₂ := by
  induction hp with
  | nil => intro l hl; exact ⟨l, List.Perm.refl _, hl⟩
  | cons x _ ih =>
    intro l hl
    obtain ⟨a, l₀, rfl, ha, hl₀⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨l', hp', hl'⟩ := ih l₀ hl₀
    exact ⟨a :: l', hp'.cons a, by simp [ha, hl']⟩
  | swap x y t =>
    intro l hl
    obtain ⟨a, l₀, rfl, ha, hl₀⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨b, l₁, rfl, hb, hl₁⟩ := List.map_eq_cons_iff.1 hl₀
    exact ⟨b :: a :: l₁, List.Perm.swap b a l₁, by simp [ha, hb, hl₁]⟩
  | trans _ _ ih₁ ih₂ =>
    intro l hl
    obtain ⟨l', hp', hl'⟩ := ih₁ l hl
    obtain ⟨l'', hp'', hl''⟩ := ih₂ l' hl'
    exact ⟨l'', hp'.trans hp'', hl''⟩

lemma map_congr_of {α β : Type*} (f : α → β) (g : α → α) (hg : ∀ x y, f x = f y → f (g x) = f (g y))
    {l₁ l₂ : List α} (h : l₁.map f = l₂.map f) : (l₁.map g).map f = (l₂.map g).map f := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a l ih => cases l₂ with
    | nil => simp at h
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨hg a b h.1, ih h.2⟩

lemma unlift {R : List (Edge n ℝ)} :
    ∀ {E : List (Edge (n + 1) ℝ)}, E.map Edge.sk = (R.map Edge.lift).map Edge.sk →
      ∃ R' : List (Edge n ℝ), E = R'.map Edge.lift ∧ R'.map Edge.sk = R.map Edge.sk := by
  induction R with
  | nil => intro E h; simp at h; exact ⟨[], by simp [h], rfl⟩
  | cons r R ih =>
    intro E h
    simp only [List.map_cons] at h
    obtain ⟨x, E', rfl, hx, hE'⟩ := List.map_eq_cons_iff.1 h
    obtain ⟨R', rfl, hR'⟩ := ih hE'
    obtain ⟨xu, xv, xs, xc⟩ := x
    simp only [Edge.sk, Edge.lift, Edge.mk.injEq, and_true] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨⟨r.src, r.tgt, r.shift, xc⟩ :: R', rfl, by simp [Edge.sk, hR']⟩

lemma arm_of_sk {x : Edge (n + 1) ℝ} {a : StarArm n ℝ} (h : x.sk = (armEdge a).sk) :
    x = armEdge ⟨a.tgt, a.shift, x.cond⟩ := by
  obtain ⟨xu, xv, xs, xc⟩ := x
  simp only [Edge.sk, armEdge, Edge.mk.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

lemma ord_of_sk {x : Edge n ℝ} {S : ℝ} {a b : StarArm n ℝ} (h : x.sk = (ordEdge S a b).sk) :
    x = ⟨a.tgt, b.tgt, b.shift - a.shift, x.cond⟩ := by
  obtain ⟨xu, xv, xs, xc⟩ := x
  simp only [Edge.sk, ordEdge, Edge.mk.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

lemma ordEdge_sk (S S' : ℝ) (a b a' b' : StarArm n ℝ) (ha : a'.tgt = a.tgt) (ha' : a'.shift = a.shift)
    (hb : b'.tgt = b.tgt) (hb' : b'.shift = b.shift) :
    (ordEdge S' a' b').sk = (ordEdge S a b).sk := by
  simp [ordEdge, Edge.sk, ha, ha', hb, hb']

lemma starNet_skel {m : ℕ} (rest : List (Edge n ℝ)) (arms : Fin m → StarArm n ℝ) :
    (starNet rest arms).skel =
      ⟨n + 1, (rest.map Edge.lift).map Edge.sk ++ (List.ofFn fun i => armEdge (arms i)).map Edge.sk⟩ := by
  simp [starNet, Net.skel, List.map_append]

lemma lift_sk (R R' : List (Edge n ℝ)) (h : R'.map Edge.sk = R.map Edge.sk) :
    (R'.map Edge.lift).map Edge.sk = (R.map Edge.lift).map Edge.sk := by
  rw [List.map_map, List.map_map]
  have : (Edge.sk ∘ (Edge.lift : Edge n ℝ → Edge (n + 1) ℝ)) =
      (fun e : Edge n Unit => (⟨e.src.castSucc, e.tgt.castSucc, e.shift, ()⟩ : Edge (n + 1) Unit)) ∘
        Edge.sk := by
    funext e; rfl
  rw [this, ← List.map_map, ← List.map_map, h]

/-- Uppdelning av ett nät med stjärnans skelett. -/
lemma decomp_star {m : ℕ} (rest : List (Edge n ℝ)) (arms : Fin m → StarArm n ℝ) {H : Net ℝ}
    (h : H.skel = (starNet rest arms).skel) :
    ∃ R : List (Edge n ℝ), ∃ A : List (Edge (n + 1) ℝ), H = ⟨n + 1, R.map Edge.lift ++ A⟩ ∧
      R.map Edge.sk = rest.map Edge.sk ∧
      A.map Edge.sk = (List.ofFn fun i => armEdge (arms i)).map Edge.sk := by
  rw [starNet_skel] at h
  obtain ⟨E, rfl, hE⟩ := skel_eq_mk h
  obtain ⟨E1, E2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hE
  obtain ⟨R, rfl, hR⟩ := unlift h1
  exact ⟨R, E2, rfl, hR, h2⟩

lemma pos_append {F : Subfield ℝ} {N : ℕ} {A B : List (Edge N ℝ)} (h : Pos F ⟨N, A ++ B⟩) :
    Pos F ⟨N, A⟩ ∧ Pos F ⟨N, B⟩ :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

lemma pos_lift {F : Subfield ℝ} {R : List (Edge n ℝ)} (h : Pos F ⟨n + 1, R.map Edge.lift⟩) :
    Pos F ⟨n, R⟩ :=
  fun e he => h _ (List.mem_map.2 ⟨e, he, rfl⟩)

end skel

/-! ## Transport: samma drag med positiva konduktanser i `F` -/

lemma two_mem (F : Subfield ℝ) : (2 : ℝ) ∈ F := by
  have h := F.add_mem F.one_mem F.one_mem; rwa [one_add_one_eq_two] at h

set_option maxHeartbeats 1000000 in
/-- **Kärnan i Sats 2.** Varje drag `G → G'` kan göras på varje nät `H` med samma skelett och
positiva konduktanser i `F`, med delningsval i `F`, och ger ett nät med samma skelett som `G'`. -/
theorem PMove.transport (F : Subfield ℝ) {S : Set ℝ} {G G' : Net ℝ} (h : PMove S G G')
    (H : Net ℝ) (hsk : H.skel = G.skel) (hpos : Pos F H) :
    ∃ H', PMove F H H' ∧ H'.skel = G'.skel ∧ Pos F H' := by
  cases h with
  | perm n E E' hp =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    obtain ⟨EH', hp', hEH'⟩ := perm_lift Edge.sk (hp.map Edge.sk) EH hEH
    exact ⟨⟨n, EH'⟩, PMove.perm n EH EH' hp', by rw [mk_skel, hEH']; rfl,
      fun e he => hpos e (hp'.mem_iff.2 he)⟩
  | rev n e rest =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    obtain ⟨x, R, rfl, hx, hR⟩ := map_eq_cons_sk (R := rest) (by simpa using hEH)
    refine ⟨⟨n, x.rev :: R⟩, PMove.rev n x R, ?_, ?_⟩
    · rw [mk_skel, mk_skel, List.map_cons, List.map_cons, hR]
      obtain ⟨_, _, _, _⟩ := x
      obtain ⟨_, _, _, _⟩ := e
      simp only [Edge.sk, Edge.mk.injEq] at hx ⊢
      simp [Edge.rev, Edge.sk, hx]
    · refine pos_of_mem fun e' he' => ?_
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact hpos x (by simp)
      · exact hpos e' (List.mem_cons_of_mem _ he')
  | relabel n σ E =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    refine ⟨⟨n, EH.map (Edge.relabel σ)⟩, PMove.relabel n σ EH, ?_, ?_⟩
    · rw [mk_skel, mk_skel]
      congr 1
      refine map_congr_of Edge.sk (Edge.relabel σ) (fun x y hxy => ?_) hEH
      obtain ⟨_, _, _, _⟩ := x
      obtain ⟨_, _, _, _⟩ := y
      simp only [Edge.sk, Edge.mk.injEq, and_true] at hxy
      simp [Edge.sk, Edge.relabel, hxy]
    · refine pos_of_mem fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
      exact hpos e₀ he₀
  | parallel n u v s c₁ c₂ rest =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    obtain ⟨x, E1, rfl, hx, hE1⟩ := map_eq_cons_sk hEH
    obtain ⟨y, R, rfl, hy, hR⟩ := map_eq_cons_sk hE1
    rw [Edge.eq_of_sk hx, Edge.eq_of_sk hy] at hpos ⊢
    refine ⟨⟨n, ⟨u, v, s, x.cond + y.cond⟩ :: R⟩, PMove.parallel n u v s _ _ R, ?_, ?_⟩
    · rw [mk_skel, mk_skel, List.map_cons, List.map_cons, hR]; rfl
    · refine pos_of_mem fun e he => ?_
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · have h1 := hpos _ (List.mem_cons_self ..)
        have h2 := hpos _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨add_pos h1.1 h2.1, F.add_mem h1.2 h2.2⟩
      · exact hpos e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  | parallelSplit n u v s c c₁ c₂ rest hc _ _ =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    obtain ⟨x, R, rfl, hx, hR⟩ := map_eq_cons_sk hEH
    rw [Edge.eq_of_sk hx] at hpos ⊢
    have hx0 := hpos _ (List.mem_cons_self ..)
    refine ⟨⟨n, ⟨u, v, s, x.cond / 2⟩ :: ⟨u, v, s, x.cond / 2⟩ :: R⟩,
      PMove.parallelSplit n u v s _ _ _ R (by ring) (F.div_mem hx0.2 (two_mem F))
        (F.div_mem hx0.2 (two_mem F)), ?_, ?_⟩
    · rw [mk_skel, mk_skel, List.map_cons, List.map_cons, List.map_cons, List.map_cons, hR]; rfl
    · refine pos_of_mem fun e he => ?_
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨by linarith [hx0.1], F.div_mem hx0.2 (two_mem F)⟩
      · exact ⟨by linarith [hx0.1], F.div_mem hx0.2 (two_mem F)⟩
      · exact hpos e (List.mem_cons_of_mem _ he)
  | addLoop n u c _ E =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    refine ⟨⟨n, ⟨u, u, 0, 1⟩ :: EH⟩, PMove.addLoop n u 1 F.one_mem EH, ?_, ?_⟩
    · rw [mk_skel, mk_skel, List.map_cons, List.map_cons, hEH]; rfl
    · refine pos_of_mem fun e he => ?_
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨one_pos, F.one_mem⟩
      · exact hpos e he
  | removeLoop n u c E =>
    obtain ⟨EH, rfl, hEH⟩ := skel_eq_mk hsk
    obtain ⟨x, R, rfl, hx, hR⟩ := map_eq_cons_sk hEH
    rw [Edge.eq_of_sk hx] at hpos ⊢
    exact ⟨⟨n, R⟩, PMove.removeLoop n u _ R, by rw [mk_skel, mk_skel, hR],
      fun e he => hpos e (List.mem_cons_of_mem _ he)⟩
  | star1 n rest a ha =>
    obtain ⟨R, A, rfl, hR, hA⟩ := decomp_star rest ![a] hsk
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, List.map_cons,
      List.map_nil] at hA
    obtain ⟨x, A', rfl, hx, hA'⟩ := List.map_eq_cons_iff.1 hA
    obtain rfl := List.map_eq_nil_iff.1 hA'
    rw [arm_of_sk hx] at hpos ⊢
    have hx0 := (pos_append hpos).2 _ (List.mem_singleton_self _)
    refine ⟨⟨n, R⟩, ?_, by rw [mk_skel, mk_skel, hR], pos_lift (pos_append hpos).1⟩
    have := PMove.star1 (S := (F : Set ℝ)) n R ⟨a.tgt, a.shift, x.cond⟩ hx0.1.ne'
    simpa [starNet] using this
  | unstar1 n rest a ha _ =>
    obtain ⟨R, rfl, hR⟩ := skel_eq_mk hsk
    refine ⟨starNet R ![⟨a.tgt, a.shift, 1⟩], PMove.unstar1 n R _ one_ne_zero F.one_mem, ?_, ?_⟩
    · rw [starNet_skel, starNet_skel, lift_sk _ _ hR]; simp [armEdge, Edge.sk]
    · refine pos_of_mem fun e he => ?_
      simp only [starNet, List.mem_append, List.mem_map, List.mem_ofFn] at he
      rcases he with ⟨e₀, he₀, rfl⟩ | ⟨i, rfl⟩
      · exact hpos e₀ he₀
      · fin_cases i; exact ⟨one_pos, F.one_mem⟩
  | star2 n rest a b hS =>
    obtain ⟨R, A, rfl, hR, hA⟩ := decomp_star rest ![a, b] hsk
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.head_cons, List.map_cons, List.map_nil] at hA
    obtain ⟨x, A1, rfl, hx, hA1⟩ := List.map_eq_cons_iff.1 hA
    obtain ⟨y, A2, rfl, hy, hA2⟩ := List.map_eq_cons_iff.1 hA1
    obtain rfl := List.map_eq_nil_iff.1 hA2
    rw [arm_of_sk hx, arm_of_sk hy] at hpos ⊢
    have hx0 := (pos_append hpos).2 _ (List.mem_cons_self ..)
    have hy0 := (pos_append hpos).2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    set a' : StarArm n ℝ := ⟨a.tgt, a.shift, x.cond⟩
    set b' : StarArm n ℝ := ⟨b.tgt, b.shift, y.cond⟩
    have hS' : a'.cond + b'.cond ≠ 0 := (add_pos hx0.1 hy0.1).ne'
    refine ⟨mesh2 R a' b', ?_, ?_, ?_⟩
    · have := PMove.star2 (S := (F : Set ℝ)) n R a' b' hS'
      simpa [starNet] using this
    · simp only [mesh2, mk_skel, List.map_append, hR, List.map_cons, List.map_nil]
      rw [ordEdge_sk _ _ a b a' b' rfl rfl rfl rfl]
    · refine pos_of_mem fun e he => ?_
      simp only [mesh2, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact pos_lift (pos_append hpos).1 e he
      · exact ⟨div_pos (mul_pos hx0.1 hy0.1) (add_pos hx0.1 hy0.1),
          ordEdge_mem F (F.add_mem hx0.2 hy0.2) hx0.2 hy0.2⟩
  | unstar2 n rest a b hS _ _ =>
    have hsk' : H.skel = ⟨n, (rest ++ [ordEdge (a.cond + b.cond) a b]).map Edge.sk⟩ := hsk
    obtain ⟨E, rfl, hE⟩ := skel_eq_mk hsk'
    rw [List.map_append] at hE
    obtain ⟨R, X1, rfl, hR, hX⟩ := List.map_eq_append_iff.1 hE
    try simp only [List.map_cons, List.map_nil] at hX
    obtain ⟨x, X2, rfl, hx, hX2⟩ := List.map_eq_cons_iff.1 hX
    obtain rfl := List.map_eq_nil_iff.1 hX2
    rw [ord_of_sk hx] at hpos ⊢
    have hx0 := (pos_append hpos).2 _ (List.mem_singleton_self _)
    set d := x.cond
    set a' : StarArm n ℝ := ⟨a.tgt, a.shift, 2 * d⟩
    set b' : StarArm n ℝ := ⟨b.tgt, b.shift, 2 * d⟩
    have hd : d ≠ 0 := hx0.1.ne'
    have e1 : a'.cond * b'.cond / (a'.cond + b'.cond) = d := by
      simp only [a', b']; field_simp; ring
    have hm : mesh2 R a' b' = ⟨n, R ++ [⟨a.tgt, b.tgt, b.shift - a.shift, d⟩]⟩ := by
      unfold mesh2 ordEdge; rw [e1]
    rw [← hm]
    refine ⟨starNet R ![a', b'], PMove.unstar2 n R a' b' (add_pos (mul_pos two_pos hx0.1) (mul_pos two_pos hx0.1)).ne'
      (F.mul_mem (two_mem F) hx0.2) (F.mul_mem (two_mem F) hx0.2), ?_, ?_⟩
    · rw [starNet_skel, starNet_skel, lift_sk _ _ hR]; simp [armEdge, Edge.sk, a', b']
    · refine pos_of_mem fun e he => ?_
      rcases List.mem_append.1 he with he | he
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
        exact (pos_append hpos).1 e₀ he₀
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he
        fin_cases i <;>
          exact ⟨mul_pos two_pos hx0.1, F.mul_mem (two_mem F) hx0.2⟩
  | star3 n rest a b c hS =>
    obtain ⟨R, A, rfl, hR, hA⟩ := decomp_star rest ![a, b, c] hsk
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.head_cons, List.map_cons, List.map_nil] at hA
    obtain ⟨x, A1, rfl, hx, hA1⟩ := List.map_eq_cons_iff.1 hA
    obtain ⟨y, A2, rfl, hy, hA2⟩ := List.map_eq_cons_iff.1 hA1
    obtain ⟨z, A3, rfl, hz, hA3⟩ := List.map_eq_cons_iff.1 hA2
    obtain rfl := List.map_eq_nil_iff.1 hA3
    rw [arm_of_sk hx, arm_of_sk hy, arm_of_sk hz] at hpos ⊢
    have hx0 := (pos_append hpos).2 _ (List.mem_cons_self ..)
    have hy0 := (pos_append hpos).2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hz0 := (pos_append hpos).2 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    set a' : StarArm n ℝ := ⟨a.tgt, a.shift, x.cond⟩
    set b' : StarArm n ℝ := ⟨b.tgt, b.shift, y.cond⟩
    set c' : StarArm n ℝ := ⟨c.tgt, c.shift, z.cond⟩
    have hSpos : 0 < a'.cond + b'.cond + c'.cond := add_pos (add_pos hx0.1 hy0.1) hz0.1
    have hSF : a'.cond + b'.cond + c'.cond ∈ F := F.add_mem (F.add_mem hx0.2 hy0.2) hz0.2
    refine ⟨mesh3 R a' b' c', ?_, ?_, ?_⟩
    · have := PMove.star3 (S := (F : Set ℝ)) n R a' b' c' hSpos.ne'
      simpa [starNet] using this
    · simp only [mesh3, mk_skel, List.map_append, hR, List.map_cons, List.map_nil]
      rw [ordEdge_sk _ _ a b a' b' rfl rfl rfl rfl, ordEdge_sk _ _ a c a' c' rfl rfl rfl rfl,
        ordEdge_sk _ _ b c b' c' rfl rfl rfl rfl]
    · refine pos_of_mem fun e he => ?_
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with he | rfl | rfl | rfl
      · exact pos_lift (pos_append hpos).1 e he
      · exact ⟨div_pos (mul_pos hx0.1 hy0.1) hSpos, ordEdge_mem F hSF hx0.2 hy0.2⟩
      · exact ⟨div_pos (mul_pos hx0.1 hz0.1) hSpos, ordEdge_mem F hSF hx0.2 hz0.2⟩
      · exact ⟨div_pos (mul_pos hy0.1 hz0.1) hSpos, ordEdge_mem F hSF hy0.2 hz0.2⟩
  | unstar3 n rest a b c hS _ _ _ =>
    have hsk' : H.skel = ⟨n, (rest ++ [ordEdge (a.cond + b.cond + c.cond) a b,
        ordEdge (a.cond + b.cond + c.cond) a c, ordEdge (a.cond + b.cond + c.cond) b c]).map Edge.sk⟩ :=
      hsk
    obtain ⟨E, rfl, hE⟩ := skel_eq_mk hsk'
    rw [List.map_append] at hE
    obtain ⟨R, X1, rfl, hR, hX⟩ := List.map_eq_append_iff.1 hE
    try simp only [List.map_cons, List.map_nil] at hX
    obtain ⟨x, X2, rfl, hx, hX2⟩ := List.map_eq_cons_iff.1 hX
    obtain ⟨y, X3, rfl, hy, hX3⟩ := List.map_eq_cons_iff.1 hX2
    obtain ⟨z, X4, rfl, hz, hX4⟩ := List.map_eq_cons_iff.1 hX3
    obtain rfl := List.map_eq_nil_iff.1 hX4
    rw [ord_of_sk hx, ord_of_sk hy, ord_of_sk hz] at hpos ⊢
    have hx0 := (pos_append hpos).2 _ (List.mem_cons_self ..)
    have hy0 := (pos_append hpos).2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hz0 := (pos_append hpos).2 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    -- x = c_a c_b / S, y = c_a c_c / S, z = c_b c_c / S
    set X := x.cond
    set Y := y.cond
    set W := z.cond
    have hX0 : 0 < X := hx0.1
    have hY0 : 0 < Y := hy0.1
    have hW0 : 0 < W := hz0.1
    set σ := X * Y + X * W + Y * W with hσ
    have hσ0 : 0 < σ := by positivity
    have hσF : σ ∈ F := F.add_mem (F.add_mem (F.mul_mem hx0.2 hy0.2) (F.mul_mem hx0.2 hz0.2))
      (F.mul_mem hy0.2 hz0.2)
    set a' : StarArm n ℝ := ⟨a.tgt, a.shift, σ / W⟩
    set b' : StarArm n ℝ := ⟨b.tgt, b.shift, σ / Y⟩
    set c' : StarArm n ℝ := ⟨c.tgt, c.shift, σ / X⟩
    have e1 : a'.cond * b'.cond / (a'.cond + b'.cond + c'.cond) = X := by
      simp only [a', b', c']; rw [hσ]; field_simp
    have e2 : a'.cond * c'.cond / (a'.cond + b'.cond + c'.cond) = Y := by
      simp only [a', b', c']; rw [hσ]; field_simp
    have e3 : b'.cond * c'.cond / (a'.cond + b'.cond + c'.cond) = W := by
      simp only [a', b', c']; rw [hσ]; field_simp
    have hm : mesh3 R a' b' c' = ⟨n, R ++ [⟨a.tgt, b.tgt, b.shift - a.shift, X⟩,
        ⟨a.tgt, c.tgt, c.shift - a.shift, Y⟩, ⟨b.tgt, c.tgt, c.shift - b.shift, W⟩]⟩ := by
      unfold mesh3 ordEdge; rw [e1, e2, e3]
    rw [← hm]
    have ha' : 0 < a'.cond := div_pos hσ0 hW0
    have hb' : 0 < b'.cond := div_pos hσ0 hY0
    have hc' : 0 < c'.cond := div_pos hσ0 hX0
    refine ⟨starNet R ![a', b', c'], PMove.unstar3 n R a' b' c' (by positivity)
      (F.div_mem hσF hz0.2) (F.div_mem hσF hy0.2) (F.div_mem hσF hx0.2), ?_, ?_⟩
    · rw [starNet_skel, starNet_skel, lift_sk _ _ hR]; simp [armEdge, Edge.sk, a', b', c']
    · refine pos_of_mem fun e he => ?_
      rcases List.mem_append.1 he with he | he
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
        exact (pos_append hpos).1 e₀ he₀
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he
        fin_cases i
        · exact ⟨ha', F.div_mem hσF hz0.2⟩
        · exact ⟨hb', F.div_mem hσF hy0.2⟩
        · exact ⟨hc', F.div_mem hσF hx0.2⟩

/-! ## Torusbyten -/

lemma skel_liftX (d : ℕ) [NeZero d] (G : Net ℝ) : (G.liftX d).skel = G.skel.liftX d := by
  simp only [Net.skel, Net.liftX, List.map_flatMap, List.flatMap_map, List.map_ofFn]
  rfl

lemma skel_transform (φ : ℤ × ℤ →+ ℤ × ℤ) (G : Net ℝ) :
    (G.transform φ).skel = G.skel.transform φ := by
  simp only [Net.skel, Net.transform, List.map_map]
  rfl

lemma coverStep_pos (F : Subfield ℝ) {G G' : Net ℝ} (h : CoverStep G G') (hG : Pos F G) : Pos F G' := by
  intro e he
  cases h with
  | lift d G =>
    obtain ⟨e₀, he₀, he'⟩ := List.mem_flatMap.1 he
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 he'
    exact hG e₀ he₀
  | transform φ G =>
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact hG e₀ he₀

theorem coverStep_transport (F : Subfield ℝ) {G G' : Net ℝ} (h : CoverStep G G')
    (H : Net ℝ) (hsk : H.skel = G.skel) (hpos : Pos F H) :
    ∃ H', CoverStep H H' ∧ H'.skel = G'.skel ∧ Pos F H' := by
  cases h with
  | lift d G =>
    exact ⟨H.liftX d, CoverStep.lift d H, by rw [skel_liftX, skel_liftX, hsk],
      coverStep_pos F (CoverStep.lift d H) hpos⟩
  | transform φ G =>
    exact ⟨H.transform φ.toAddMonoidHom, CoverStep.transform φ H,
      by rw [skel_transform, skel_transform, hsk], coverStep_pos F (CoverStep.transform φ H) hpos⟩

/-! ## Sats 2 -/

/-- Hela följden kan transporteras. -/
theorem transport_reach (F : Subfield ℝ) {S : Set ℝ} {G₀ G : Net ℝ}
    (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G)
    (H₀ : Net ℝ) (hsk : H₀.skel = G₀.skel) (hpos : Pos F H₀) :
    ∃ H, Relation.ReflTransGen (fun G G' => PMove F G G' ∨ CoverStep G G') H₀ H ∧
      H.skel = G.skel ∧ Pos F H := by
  induction hreach with
  | refl => exact ⟨H₀, Relation.ReflTransGen.refl, hsk, hpos⟩
  | tail _ hm ih =>
    obtain ⟨H, hH, hHs, hHp⟩ := ih
    rcases hm with hm | hm
    · obtain ⟨H', h1, h2, h3⟩ := hm.transport F H hHs hHp
      exact ⟨H', hH.tail (Or.inl h1), h2, h3⟩
    · obtain ⟨H', h1, h2, h3⟩ := coverStep_transport F hm H hHs hHp
      exact ⟨H', hH.tail (Or.inr h1), h2, h3⟩

/-- **Sats 2 (hindret är en egenskap hos grafen).** Låt `H₀` ha positiva konduktanser i `F` och
vara hindrat. Låt `G₀` ha samma skelett som `H₀` och **godtyckliga** reella konduktanser. Då ger
ingen ändlig följd av drag (med godtyckliga delningsval i `S`) och torusbyten från `G₀` ett
minimalt nät. Hypoteserna gäller bara **positiva** nät: `NotMin` (Lemma 4, för positiva nät med
konduktanser i `F`) och `hcomb` (har två nät samma skelett och är målnätet positivt, så är de
minimala samtidigt; GK:s minimalitet beror bara på grafen).

Rättat 2026-11-28 efter granskningen (`GRANSKNING.md` 3.1): i den första versionen gällde `NotMin`
och `hcomb` för alla reella konduktanser, också 0, och då motsäger hypoteserna att 3⁶ är minimalt
(se `Graph.lean`, `gammal_formulering_motsagelse`). -/
theorem sats2 (F : Subfield ℝ) (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → PosR G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (H₀ : Net ℝ) (hpos : Pos F H₀) (hobs : Obstructed F H₀.specPoly)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = H₀.skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G := by
  obtain ⟨H, hH, hHs, hHp⟩ := transport_reach F hreach H₀ hsk.symm hpos
  have hHpos : PosR H := fun e he => (hHp e he).1
  intro hmin
  obtain ⟨hF, hO⟩ := invariant_reach F (PMove F) (fun _ _ h => h.field_hyp F)
    (fun _ _ h => h.det_hyp) (fun e he => (hpos e he).2) hobs hH
  exact NotMin H hF hHpos hO (hcomb G H hHpos hHs.symm hmin)

/-- **Rimlighetskontroll**: hypotesen `hcomb` är uppfylld av den naturliga modellen
"grafen har en egenskap `P` och alla konduktanser är positiva". -/
theorem hcomb_model (P : Net Unit → Prop) :
    ∀ G H : Net ℝ, PosR H → G.skel = H.skel →
      (P G.skel ∧ PosR G) → (P H.skel ∧ PosR H) := by
  intro G H hH hsk hG
  exact ⟨hsk ▸ hG.1, hH⟩

end GaloisUtv
