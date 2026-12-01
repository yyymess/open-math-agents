import OMAStatements.S_mo_443843

-- Problem: mo-443843: Direct summands of restrictions to a maximal unipotent Lie subalgebra (disproof)
-- Upstream: formal-conjectures statements/mo-443843.lean:0 (declaration OMA.S_mo_443843.main)
-- Credit: @yyymess (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
The answer is negative (Q. Zhao in the comments of the source); here g = sl2 x sl2, n = span(e1, e2) and N is the
3-dimensional module C[x,y]/(x,y)^2.
1. On a finite-dimensional sl2-module M the spaces ker E and im F are complementary. Elementary proof: on ker E one has
   E^k F^k = k! H (H - 1) ... (H - k + 1) and F is nilpotent, so H is diagonalizable on ker E with eigenvalues in N. If
   0 != v = F w with E v = 0 and H v = n v, then w can be corrected by an element of ker F to a vector of weight n + 2, and
   F E^(k+1) w = -(k+1)(n+2+k) E^k w contradicts the nilpotency of E.
2. Hence for commuting sl2-triples ker(E E2) = ker E + ker E2 on M. This property passes to direct summands for n.
3. It fails for N: x y kills 1, while ker x = ker y is the span of x and y.
-/

namespace Uni
open Module

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

/-- An eigenvector of `ad H` with nonzero eigenvalue is nilpotent. -/
lemma nil_of_comm (H A : End ℂ M) (c : ℂ) (hc : c ≠ 0) (h : H * A - A * H = c • A) : IsNilpotent A := by
  have hk : ∀ k : ℕ, H * A ^ k - A ^ k * H = ((k : ℂ) * c) • A ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : H * A ^ (k + 1) - A ^ (k + 1) * H = (H * A ^ k - A ^ k * H) * A + A ^ k * (H * A - A * H) := by
        rw [pow_succ]; noncomm_ring
      rw [e, ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
      congr 1; push_cast; ring
  by_contra hA
  have hne : ∀ k : ℕ, A ^ k ≠ 0 := fun k hk0 => hA ⟨k, hk0⟩
  set ad : End ℂ (End ℂ M) := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H with had
  have hli := Module.End.eigenvectors_linearIndependent' ad (fun k : ℕ => (k : ℂ) * c)
    (fun a b hab => by
      have : (a : ℂ) = b := mul_right_cancel₀ hc hab
      exact_mod_cast this) (fun k => A ^ k) (fun k => by
      refine ⟨Module.End.mem_eigenspace_iff.2 ?_, hne k⟩
      simp only [had, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      exact hk k)
  have := hli.finite
  exact not_finite ℕ

structure Sl2 (E F H : End ℂ M) : Prop where
  ef : E * F - F * E = H
  he : H * E - E * H = (2 : ℂ) • E
  hf : H * F - F * H = (-2 : ℂ) • F

variable {E F H : End ℂ M}

lemma Sl2.symm (t : Sl2 E F H) : Sl2 F E (-H) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← t.ef]; abel
  · have := t.hf
    have e : -H * F - F * -H = -(H * F - F * H) := by noncomm_ring
    rw [e, this, neg_smul, neg_neg]
  · have := t.he
    have e : -H * E - E * -H = -(H * E - E * H) := by noncomm_ring
    rw [e, this, neg_smul]

lemma Sl2.EF (t : Sl2 E F H) (x : M) : E (F x) = F (E x) + H x := by
  have := congrArg (fun A : End ℂ M => A x) t.ef
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
  rw [← this]; abel

lemma Sl2.HE (t : Sl2 E F H) (x : M) : H (E x) = E (H x) + (2 : ℂ) • E x := by
  have := congrArg (fun A : End ℂ M => A x) t.he
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
  rw [← this]; abel

lemma Sl2.HF (t : Sl2 E F H) (x : M) : H (F x) = F (H x) - (2 : ℂ) • F x := by
  have := congrArg (fun A : End ℂ M => A x) t.hf
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
  rw [sub_eq_add_neg, ← neg_smul, ← this]; abel

lemma Sl2.HFk (t : Sl2 E F H) (k : ℕ) (x : M) : H ((F ^ k) x) = (F ^ k) (H x) - (2 * k : ℂ) • (F ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, t.HF, ih, Module.End.mul_apply, map_sub, map_smul, sub_sub, ← add_smul]
    congr 2; push_cast; ring

lemma Sl2.EFk (t : Sl2 E F H) (k : ℕ) (x : M) (hx : E x = 0) :
    E ((F ^ (k + 1)) x) = (k + 1 : ℂ) • (F ^ k) (H x - (k : ℂ) • x) := by
  induction k with
  | zero => simp [t.EF, hx]
  | succ k ih =>
    rw [pow_succ' F (k + 1), Module.End.mul_apply, t.EF, ih, t.HFk, map_smul]
    have e : F ((F ^ k) (H x - (k : ℂ) • x)) = (F ^ (k + 1)) (H x - (k : ℂ) • x) := by
      rw [pow_succ' F k, Module.End.mul_apply]
    rw [e]
    simp only [map_sub, map_smul]
    push_cast
    module

/-- The product of `H - j` for `j < k`. -/
def Pk (H : End ℂ M) : ℕ → End ℂ M
  | 0 => 1
  | k + 1 => (H - (k : ℂ) • 1) * Pk H k

lemma Pk_comm (H : End ℂ M) (k : ℕ) (x : M) : Pk H k (H x) = H (Pk H k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Pk, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ih, map_sub, map_smul]

lemma Pk_comm' (H : End ℂ M) (k : ℕ) (j : ℂ) (x : M) : Pk H k (H x - j • x) = H (Pk H k x) - j • Pk H k x := by
  rw [map_sub, map_smul, Pk_comm]

lemma Sl2.onK (t : Sl2 E F H) (k : ℕ) (x : M) (hx : E x = 0) :
    (E ^ k) ((F ^ k) x) = (k.factorial : ℂ) • Pk H k x := by
  induction k generalizing x with
  | zero => simp [Pk]
  | succ k ih =>
    have hx' : E (H x - (k : ℂ) • x) = 0 := by
      have := t.HE x
      rw [hx, map_zero, smul_zero, add_zero] at this
      rw [map_sub, map_smul, hx, smul_zero, sub_zero, ← this]
    rw [pow_succ E k, Module.End.mul_apply, t.EFk k x hx, map_smul, ih _ hx', Pk_comm', smul_smul, Nat.factorial_succ]
    simp only [Pk, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    congr 1
    push_cast; ring

lemma Sl2.nilE (t : Sl2 E F H) : IsNilpotent E := nil_of_comm H E 2 two_ne_zero t.he
lemma Sl2.nilF (t : Sl2 E F H) : IsNilpotent F := nil_of_comm H F (-2) (by norm_num) t.hf

lemma Sl2.killed (t : Sl2 E F H) : ∃ N : ℕ, ∀ x : M, E x = 0 → Pk H N x = 0 := by
  obtain ⟨N, hN⟩ := t.nilF
  refine ⟨N, fun x hx => ?_⟩
  have := t.onK N x hx
  rw [hN, LinearMap.zero_apply, map_zero] at this
  have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  exact (smul_eq_zero.1 this.symm).resolve_left hf

lemma eig (S : Submodule ℂ M) (hS : ∀ x ∈ S, H x ∈ S) (N : ℕ) (x : M) (hx : x ∈ S) (hx0 : x ≠ 0) (hP : Pk H N x = 0) :
    ∃ (n : ℕ) (v : M), v ∈ S ∧ v ≠ 0 ∧ H v = (n : ℂ) • v := by
  have hmem : ∀ k, Pk H k x ∈ S := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      simp only [Pk, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact S.sub_mem (hS _ ih) (S.smul_mem _ ih)
  induction N with
  | zero => exact absurd hP hx0
  | succ N ih =>
    by_cases h : Pk H N x = 0
    · exact ih h
    · refine ⟨N, _, hmem N, h, ?_⟩
      simp only [Pk, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hP
      exact sub_eq_zero.1 hP

lemma Sl2.disj (t : Sl2 E F H) : Disjoint (LinearMap.ker E) (LinearMap.range F) := by
  rw [Submodule.disjoint_def]
  by_contra! hcon
  obtain ⟨x, hxK, hxF, hx0⟩ := hcon
  obtain ⟨N, hN⟩ := t.killed
  obtain ⟨n, v, hv, hv0, hHv⟩ := eig (H := H) (LinearMap.ker E ⊓ LinearMap.range F) (by
    rintro y ⟨hy1, w, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker] at hy1 ⊢
      have := t.HE (F w)
      rw [hy1, map_zero, smul_zero, add_zero] at this
      exact this.symm
    · exact ⟨H w - (2 : ℂ) • w, by rw [map_sub, map_smul, t.HF]⟩) N x ⟨hxK, hxF⟩ hx0 (hN x hxK)
  obtain ⟨hvK, w, hw⟩ := hv
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hvK
  -- correct `w` to a weight vector
  obtain ⟨N', hN'⟩ := t.symm.killed
  have hstab : ∀ l ∈ LinearMap.ker F, (H - ((n : ℂ) + 2) • (1 : End ℂ M)) l ∈ LinearMap.ker F := by
    intro l hl
    rw [LinearMap.mem_ker] at hl ⊢
    have := t.HF l
    rw [hl, map_zero, smul_zero, sub_zero] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hl, smul_zero, sub_zero]
    exact this.symm
  set R := (H - ((n : ℂ) + 2) • (1 : End ℂ M)).restrict hstab with hR
  have hinj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨l, hl⟩ h0
    have h1 : H l = ((n : ℂ) + 2) • l := by
      have := congrArg Subtype.val h0
      simp only [hR, LinearMap.restrict_coe_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ZeroMemClass.coe_zero] at this
      exact sub_eq_zero.1 this
    have h2 : ∀ k, ∃ c : ℂ, c ≠ 0 ∧ Pk (-H) k l = c • l := by
      intro k
      induction k with
      | zero => exact ⟨1, one_ne_zero, by simp [Pk]⟩
      | succ k ih =>
        obtain ⟨c, hc, hk⟩ := ih
        refine ⟨c * (-((n : ℂ) + 2) - k), mul_ne_zero hc ?_, ?_⟩
        · have : ((n : ℂ) + 2 + k) ≠ 0 := by exact_mod_cast (by omega : n + 2 + k ≠ 0)
          intro h; apply this; linear_combination -h
        · simp only [Pk, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.neg_apply, hk, map_smul, h1]
          module
    obtain ⟨c, hc, hk⟩ := h2 N'
    rw [hN' l hl] at hk
    have : l = 0 := (smul_eq_zero.1 hk.symm).resolve_left hc
    exact Subtype.ext this
  have hsurj : Function.Surjective R := LinearMap.injective_iff_surjective.1 hinj
  have hw2 : (H - ((n : ℂ) + 2) • (1 : End ℂ M)) w ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    have := t.HF w
    rw [hw, hHv] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hw]
    have e : F (H w) = (n : ℂ) • v + (2 : ℂ) • v := by rw [this]; abel
    rw [e]; module
  obtain ⟨⟨l, hl⟩, hl2⟩ := hsurj ⟨_, hw2⟩
  have hl3 : H l - ((n : ℂ) + 2) • l = H w - ((n : ℂ) + 2) • w := by
    have := congrArg Subtype.val hl2
    simpa only [hR, LinearMap.restrict_coe_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] using this
  rw [LinearMap.mem_ker] at hl
  obtain ⟨y, hy⟩ : ∃ y, y = w - l := ⟨_, rfl⟩
  have hFy : F y = v := by rw [hy, map_sub, hw, hl, sub_zero]
  have hHy : H y = ((n : ℂ) + 2) • y := by
    rw [hy, map_sub, smul_sub]
    have : H w - H l = ((n : ℂ) + 2) • w - ((n : ℂ) + 2) • l := by
      have h : H w = H l - ((n : ℂ) + 2) • l + ((n : ℂ) + 2) • w := by rw [hl3]; abel
      rw [h]; abel
    exact this
  have hHk : ∀ k : ℕ, H ((E ^ k) y) = ((n : ℂ) + 2 + 2 * k) • (E ^ k) y := by
    intro k
    induction k with
    | zero => simpa using hHy
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, t.HE, ih, map_smul, ← add_smul]
      congr 1; push_cast; ring
  have hFk : ∀ k : ℕ, F ((E ^ (k + 1)) y) = (-((k : ℂ) + 1) * ((n : ℂ) + 2 + k)) • (E ^ k) y := by
    intro k
    induction k with
    | zero =>
      have := t.EF y
      rw [hFy, hvK, hHy] at this
      simp only [zero_add, pow_one, pow_zero, Module.End.one_apply]
      have e : F (E y) = -(((n : ℂ) + 2) • y) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [e]; push_cast; module
    | succ k ih =>
      have := t.EF ((E ^ (k + 1)) y)
      rw [ih, hHk, map_smul, ← Module.End.mul_apply E, ← pow_succ'] at this
      have e : F ((E ^ (k + 1 + 1)) y) = F (E ((E ^ (k + 1)) y)) := by rw [pow_succ', Module.End.mul_apply]
      have e2 : F (E ((E ^ (k + 1)) y)) = (-((k : ℂ) + 1) * ((n : ℂ) + 2 + k)) • (E ^ (k + 1)) y -
          ((n : ℂ) + 2 + 2 * ((k + 1 : ℕ) : ℂ)) • (E ^ (k + 1)) y := by rw [this]; abel
      rw [e, e2]; push_cast; module
  have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hFy; exact hv0 hFy.symm
  obtain ⟨m, hm⟩ := t.nilE
  have hzero : ∀ k : ℕ, (E ^ k) y = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro h
      apply ih
      have := hFk k
      rw [h, map_zero] at this
      refine (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero ?_ ?_)
      · have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact neg_ne_zero.2 this
      · exact_mod_cast (by omega : n + 2 + k ≠ 0)
  exact hy0 (hzero m (by rw [hm]; rfl))

lemma Sl2.span (t : Sl2 E F H) : LinearMap.ker E ⊔ LinearMap.range F = ⊤ := by
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint t.disj
  have h2 := Submodule.finrank_add_finrank_le_of_disjoint t.symm.disj
  have h3 := LinearMap.finrank_range_add_finrank_ker E
  have h4 := LinearMap.finrank_range_add_finrank_ker F
  exact Submodule.eq_top_of_disjoint _ _ (by omega) t.disj

/-- The kernel of a product of commuting raising operators. -/
theorem Sl2.key (t : Sl2 E F H) (E2 : End ℂ M) (hE : E2 * E = E * E2) (hF : E2 * F = F * E2) (m : M)
    (hm : E (E2 m) = 0) : ∃ k l : M, m = k + l ∧ E k = 0 ∧ E2 l = 0 := by
  have cE : ∀ x, E2 (E x) = E (E2 x) := fun x => congrArg (fun A : End ℂ M => A x) hE
  have cF : ∀ x, E2 (F x) = F (E2 x) := fun x => congrArg (fun A : End ℂ M => A x) hF
  have hmt : m ∈ LinearMap.ker E ⊔ LinearMap.range F := by rw [t.span]; trivial
  obtain ⟨k, hk, _, ⟨w, rfl⟩, hsum⟩ := Submodule.mem_sup.1 hmt
  rw [LinearMap.mem_ker] at hk
  refine ⟨k, F w, hsum.symm, hk, ?_⟩
  have h1 : E (E2 k) = 0 := by rw [← cE, hk, map_zero]
  have h2 : E (E2 (F w)) = 0 := by
    have : E2 (F w) = E2 m - E2 k := by rw [← hsum, map_add]; abel
    rw [this, map_sub, hm, h1, sub_zero]
  exact (Submodule.disjoint_def.1 t.disj) _ (LinearMap.mem_ker.2 h2) ⟨E2 w, (cF w).symm⟩

end Uni

namespace Uni
open Module OMA.S_mo_443843

/-! ### The Lie algebra `sl₂`, in coordinates `(h, e, f)` -/

def S : Type := Fin 3 → ℂ

instance : AddCommGroup S := inferInstanceAs (AddCommGroup (Fin 3 → ℂ))
instance : Module ℂ S := inferInstanceAs (Module ℂ (Fin 3 → ℂ))
instance : FiniteDimensional ℂ S := inferInstanceAs (FiniteDimensional ℂ (Fin 3 → ℂ))

/-- The bracket of `a h + b e + c f` and `a' h + b' e + c' f`. -/
def br (x y : S) : S := ![x 1 * y 2 - x 2 * y 1, 2 * (x 0 * y 1 - x 1 * y 0), -2 * (x 0 * y 2 - x 2 * y 0)]

lemma S.ext' {x y : S} (h : ∀ i : Fin 3, x i = y i) : x = y := funext h

@[simp] lemma S.add_ap (x y : S) (i : Fin 3) : (x + y) i = x i + y i := rfl
@[simp] lemma S.smul_ap (c : ℂ) (x : S) (i : Fin 3) : (c • x) i = c * x i := rfl
@[simp] lemma S.zero_ap (i : Fin 3) : (0 : S) i = 0 := rfl
@[simp] lemma S.neg_ap (x : S) (i : Fin 3) : (-x) i = -x i := rfl
@[simp] lemma S.sub_ap (x y : S) (i : Fin 3) : (x - y) i = x i - y i := rfl
@[simp] lemma br0 (x y : S) : br x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
@[simp] lemma br1 (x y : S) : br x y 1 = 2 * (x 0 * y 1 - x 1 * y 0) := rfl
@[simp] lemma br2 (x y : S) : br x y 2 = -2 * (x 0 * y 2 - x 2 * y 0) := rfl

instance : LieRing S where
  bracket := br
  add_lie x y z := by
    show br (x + y) z = br x z + br y z
    refine S.ext' fun i => ?_; fin_cases i <;> simp <;> ring
  lie_add x y z := by
    show br x (y + z) = br x y + br x z
    refine S.ext' fun i => ?_; fin_cases i <;> simp <;> ring
  lie_self x := by
    show br x x = 0
    refine S.ext' fun i => ?_; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by
    show br x (br y z) = br (br x y) z + br y (br x z)
    refine S.ext' fun i => ?_; fin_cases i <;> simp <;> ring

instance : LieAlgebra ℂ S where
  lie_smul c x y := by
    show br x (c • y) = c • br x y
    refine S.ext' fun i => ?_; fin_cases i <;> simp <;> ring

@[simp] lemma S.lie_def (x y : S) : ⁅x, y⁆ = br x y := rfl

abbrev g : Type := S × S

def sh : S := ![1, 0, 0]
def se : S := ![0, 1, 0]
def sf : S := ![0, 0, 1]

@[simp] lemma sh0 : sh 0 = 1 := rfl
@[simp] lemma sh1 : sh 1 = 0 := rfl
@[simp] lemma sh2 : sh 2 = 0 := rfl
@[simp] lemma se0 : se 0 = 0 := rfl
@[simp] lemma se1 : se 1 = 1 := rfl
@[simp] lemma se2 : se 2 = 0 := rfl
@[simp] lemma sf0 : sf 0 = 0 := rfl
@[simp] lemma sf1 : sf 1 = 0 := rfl
@[simp] lemma sf2 : sf 2 = 1 := rfl

lemma g_lie (x y : g) : ⁅x, y⁆ = (br x.1 y.1, br x.2 y.2) := rfl
lemma g_lie1 (x y : g) : ⁅x, y⁆.1 = br x.1 y.1 := rfl
lemma g_lie2 (x y : g) : ⁅x, y⁆.2 = br x.2 y.2 := rfl

lemma S.ne_zero {x : S} (i : Fin 3) (h : x i ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h rfl

/-! ### The radical vanishes -/

lemma br_zero_left (x : S) : br 0 x = 0 := by refine S.ext' fun i => ?_; fin_cases i <;> simp
lemma br_zero_right (x : S) : br x 0 = 0 := by refine S.ext' fun i => ?_; fin_cases i <;> simp

/-- In an ideal of `S × S` that is abelian, the first components vanish. -/
lemma abel_first (I : LieIdeal ℂ g) (hI : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) (x : g) (hx : x ∈ I) : x.1 = 0 := by
  have step : ∀ (z : S) (y : g), y ∈ I → ((br z y.1, 0) : g) ∈ I := by
    intro z y hy
    have := I.lie_mem (x := ((z, 0) : g)) hy
    rw [g_lie] at this
    simpa [br_zero_left] using this
  -- no `(e, 0)` in `I`
  have he : ((se, 0) : g) ∉ I := by
    intro h
    have h1 := step sh _ h
    have h2 := step sf _ h
    have h3 := hI _ h1 _ h2
    rw [g_lie] at h3
    have h4 := congrArg (fun w : g => w.1 1) h3
    simp at h4
  have hf : ((sf, 0) : g) ∉ I := by
    intro h
    have h1 := step sh _ h
    have h2 := step se _ h
    have h3 := hI _ h1 _ h2
    rw [g_lie] at h3
    have h4 := congrArg (fun w : g => w.1 2) h3
    simp at h4
  have hc : x.1 2 = 0 := by
    by_contra hne
    have h1 := step se _ (step se _ hx)
    apply he
    have h2 := I.smul_mem ((-2 * x.1 2)⁻¹) h1
    have e : ((-2 * x.1 2)⁻¹ • ((br se (br se x.1), 0) : g)) = ((se, 0) : g) := by
      refine Prod.ext ?_ (smul_zero _)
      show (-2 * x.1 2)⁻¹ • br se (br se x.1) = se
      refine S.ext' fun i => ?_; fin_cases i <;> simp <;> field_simp
    rw [← e]; exact h2
  have hb : x.1 1 = 0 := by
    by_contra hne
    have h1 := step sf _ (step sf _ hx)
    apply hf
    have h2 := I.smul_mem ((-2 * x.1 1)⁻¹) h1
    have e : ((-2 * x.1 1)⁻¹ • ((br sf (br sf x.1), 0) : g)) = ((sf, 0) : g) := by
      refine Prod.ext ?_ (smul_zero _)
      show (-2 * x.1 1)⁻¹ • br sf (br sf x.1) = sf
      refine S.ext' fun i => ?_; fin_cases i <;> simp <;> field_simp
    rw [← e]; exact h2
  have ha : x.1 0 = 0 := by
    by_contra hne
    have h1 := step se _ hx
    apply he
    have h2 := I.smul_mem ((-2 * x.1 0)⁻¹) h1
    have e : ((-2 * x.1 0)⁻¹ • ((br se x.1, 0) : g)) = ((se, 0) : g) := by
      refine Prod.ext ?_ (smul_zero _)
      show (-2 * x.1 0)⁻¹ • br se x.1 = se
      refine S.ext' fun i => ?_; fin_cases i <;> simp [hb, hc] <;> field_simp
    rw [← e]; exact h2
  refine S.ext' fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

lemma abel_second (I : LieIdeal ℂ g) (hI : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) (x : g) (hx : x ∈ I) : x.2 = 0 := by
  have step : ∀ (z : S) (y : g), y ∈ I → ((0, br z y.2) : g) ∈ I := by
    intro z y hy
    have := I.lie_mem (x := ((0, z) : g)) hy
    rw [g_lie] at this
    simpa [br_zero_left] using this
  have he : ((0, se) : g) ∉ I := by
    intro h
    have h1 := step sh _ h
    have h2 := step sf _ h
    have h3 := hI _ h1 _ h2
    rw [g_lie] at h3
    have h4 := congrArg (fun w : g => w.2 1) h3
    simp at h4
  have hf : ((0, sf) : g) ∉ I := by
    intro h
    have h1 := step sh _ h
    have h2 := step se _ h
    have h3 := hI _ h1 _ h2
    rw [g_lie] at h3
    have h4 := congrArg (fun w : g => w.2 2) h3
    simp at h4
  have hc : x.2 2 = 0 := by
    by_contra hne
    have h1 := step se _ (step se _ hx)
    apply he
    have h2 := I.smul_mem ((-2 * x.2 2)⁻¹) h1
    have e : ((-2 * x.2 2)⁻¹ • ((0, br se (br se x.2)) : g)) = ((0, se) : g) := by
      refine Prod.ext (smul_zero _) ?_
      show (-2 * x.2 2)⁻¹ • br se (br se x.2) = se
      refine S.ext' fun i => ?_; fin_cases i <;> simp <;> field_simp
    rw [← e]; exact h2
  have hb : x.2 1 = 0 := by
    by_contra hne
    have h1 := step sf _ (step sf _ hx)
    apply hf
    have h2 := I.smul_mem ((-2 * x.2 1)⁻¹) h1
    have e : ((-2 * x.2 1)⁻¹ • ((0, br sf (br sf x.2)) : g)) = ((0, sf) : g) := by
      refine Prod.ext (smul_zero _) ?_
      show (-2 * x.2 1)⁻¹ • br sf (br sf x.2) = sf
      refine S.ext' fun i => ?_; fin_cases i <;> simp <;> field_simp
    rw [← e]; exact h2
  have ha : x.2 0 = 0 := by
    by_contra hne
    have h1 := step se _ hx
    apply he
    have h2 := I.smul_mem ((-2 * x.2 0)⁻¹) h1
    have e : ((-2 * x.2 0)⁻¹ • ((0, br se x.2) : g)) = ((0, se) : g) := by
      refine Prod.ext (smul_zero _) ?_
      show (-2 * x.2 0)⁻¹ • br se x.2 = se
      refine S.ext' fun i => ?_; fin_cases i <;> simp [hb, hc] <;> field_simp
    rw [← e]; exact h2
  refine S.ext' fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

lemma radical_g : LieAlgebra.radical ℂ g = ⊥ := by
  have : LieAlgebra.HasTrivialRadical ℂ g := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro I hI
    have hab : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0 := by
      intro x hx y hy
      have := hI.trivial ⟨x, hx⟩ ⟨y, hy⟩
      exact congrArg Subtype.val this
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    exact Prod.ext (abel_first I hab x hx) (abel_second I hab x hx)
  exact this.radical_eq_bot

/-! ### The maximal unipotent subalgebra -/

/-- The span of the two raising operators. -/
def nn : LieSubalgebra ℂ g where
  carrier := {x | x.1 0 = 0 ∧ x.1 2 = 0 ∧ x.2 0 = 0 ∧ x.2 2 = 0}
  add_mem' := by
    rintro x y ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [*]
  lie_mem' := by
    rintro x y ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [g_lie, *]

lemma mem_nn {x : g} : x ∈ nn ↔ x.1 0 = 0 ∧ x.1 2 = 0 ∧ x.2 0 = 0 ∧ x.2 2 = 0 := Iff.rfl

lemma uni_nn : Unipotent nn := by
  rintro ⟨x, h1, h2, h3, h4⟩
  refine ⟨3, LinearMap.ext fun y => ?_⟩
  have e : ((LieModule.toEnd ℂ g g x) ^ 3) y = (⁅x, (⁅x, (⁅x, y⁆ : g)⁆ : g)⁆ : g) := by
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LieModule.toEnd_apply_apply]
  refine e.trans ?_
  rw [g_lie, g_lie, g_lie]
  refine Prod.ext ?_ ?_
  · show br x.1 (br x.1 (br x.1 y.1)) = 0
    refine S.ext' fun i => ?_; fin_cases i <;> simp [h1, h2]
  · show br x.2 (br x.2 (br x.2 y.2)) = 0
    refine S.ext' fun i => ?_; fin_cases i <;> simp [h3, h4]

/-- A nilpotent operator has no nonzero eigenvalue. -/
lemma nil_eig (A : End ℂ g) (hA : IsNilpotent A) (v : g) (hv : v ≠ 0) (c : ℂ) (h : A v = c • v) : c = 0 := by
  obtain ⟨k, hk⟩ := hA
  have : ∀ j : ℕ, (A ^ j) v = c ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  have h1 := this k
  rw [hk, LinearMap.zero_apply] at h1
  have h2 := (smul_eq_zero.1 h1.symm).resolve_right hv
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at h2
  exact (pow_eq_zero_iff hk0).1 h2

lemma max_nn : Maximal Unipotent nn := by
  refine ⟨uni_nn, ?_⟩
  intro m hm hle y hy
  have e1 : ((se, 0) : g) ∈ m := hle (mem_nn.2 (by simp))
  have e2 : ((0, se) : g) ∈ m := hle (mem_nn.2 (by simp))
  have v1 : ((se, 0) : g) ≠ 0 := by
    intro h
    have := congrArg (fun w : g => w.1 1) h
    simp at this
  have v2 : ((0, se) : g) ≠ 0 := by
    intro h
    have := congrArg (fun w : g => w.2 1) h
    simp at this
  have c1 : y.1 2 = 0 := by
    have hz := m.lie_mem e1 hy
    have h := nil_eig _ (hm ⟨_, hz⟩) _ v1 (2 * y.1 2) (by
      rw [LieModule.toEnd_apply_apply]
      simp only [g_lie]
      refine Prod.ext ?_ ?_
      · refine S.ext' fun i => ?_; fin_cases i <;> simp
      · refine S.ext' fun i => ?_; fin_cases i <;> simp)
    simpa using h
  have c2 : y.2 2 = 0 := by
    have hz := m.lie_mem e2 hy
    have h := nil_eig _ (hm ⟨_, hz⟩) _ v2 (2 * y.2 2) (by
      rw [LieModule.toEnd_apply_apply]
      simp only [g_lie]
      refine Prod.ext ?_ ?_
      · refine S.ext' fun i => ?_; fin_cases i <;> simp
      · refine S.ext' fun i => ?_; fin_cases i <;> simp)
    simpa using h
  have a1 : y.1 0 = 0 := by
    have h := nil_eig _ (hm ⟨_, hy⟩) _ v1 (2 * y.1 0) (by
      rw [LieModule.toEnd_apply_apply]
      simp only [g_lie]
      refine Prod.ext ?_ ?_
      · refine S.ext' fun i => ?_; fin_cases i <;> simp [c1]
      · refine S.ext' fun i => ?_; fin_cases i <;> simp)
    simpa using h
  have a2 : y.2 0 = 0 := by
    have h := nil_eig _ (hm ⟨_, hy⟩) _ v2 (2 * y.2 0) (by
      rw [LieModule.toEnd_apply_apply]
      simp only [g_lie]
      refine Prod.ext ?_ ?_
      · refine S.ext' fun i => ?_; fin_cases i <;> simp
      · refine S.ext' fun i => ?_; fin_cases i <;> simp [c2])
    simpa using h
  exact mem_nn.2 ⟨a1, c1, a2, c2⟩

/-! ### The module `ℂ[x,y]/(x,y)²` -/

def Xm : End ℂ (Fin 3 → ℂ) := Matrix.toLin' !![0, 0, 0; 1, 0, 0; 0, 0, 0]
def Ym : End ℂ (Fin 3 → ℂ) := Matrix.toLin' !![0, 0, 0; 0, 0, 0; 1, 0, 0]

lemma Xm_ap (v : Fin 3 → ℂ) : Xm v = ![0, v 0, 0] := by
  ext i; fin_cases i <;> simp [Xm, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
lemma Ym_ap (v : Fin 3 → ℂ) : Ym v = ![0, 0, v 0] := by
  ext i; fin_cases i <;> simp [Ym, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

noncomputable def rhoN : nn →ₗ⁅ℂ⁆ End ℂ (Fin 3 → ℂ) where
  toFun x := (x : g).1 1 • Xm + (x : g).2 1 • Ym
  map_add' x y := by
    show ((x : g).1 1 + (y : g).1 1) • Xm + ((x : g).2 1 + (y : g).2 1) • Ym = _
    rw [add_smul, add_smul]; abel
  map_smul' c x := by
    show (c * (x : g).1 1) • Xm + (c * (x : g).2 1) • Ym = c • _
    rw [smul_add, smul_smul, smul_smul]
  map_lie' := by
    rintro ⟨x, h1, h2, h3, h4⟩ ⟨y, k1, k2, k3, k4⟩
    have e1 : br x.1 y.1 1 = 0 := by simp [h1, k1]
    have e2 : br x.2 y.2 1 = 0 := by simp [h3, k3]
    show br x.1 y.1 1 • Xm + br x.2 y.2 1 • Ym =
      (x.1 1 • Xm + x.2 1 • Ym) * (y.1 1 • Xm + y.2 1 • Ym) - (y.1 1 • Xm + y.2 1 • Ym) * (x.1 1 • Xm + x.2 1 • Ym)
    rw [e1, e2, zero_smul, zero_smul, add_zero]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.zero_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Xm_ap, Ym_ap]
    ext i
    fin_cases i <;> simp

lemma rhoN_ap (x : nn) : rhoN x = (x : g).1 1 • Xm + (x : g).2 1 • Ym := rfl

lemma rhoN_nil (x : nn) : IsNilpotent (rhoN x) := by
  refine ⟨2, ?_⟩
  rw [rhoN_ap]
  ext v i
  fin_cases i <;> simp [pow_two, Xm_ap, Ym_ap]

theorem final : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro hmain
  obtain ⟨M, _, _, _, σ, j, p, hpj, hcomp⟩ := hmain Uni.g Uni.radical_g Uni.nn Uni.max_nn (Fin 3 → ℂ) Uni.rhoN Uni.rhoN_nil
  have hb : ∀ x y : Uni.g, σ ⁅x, y⁆ = σ x * σ y - σ y * σ x := by
    intro x y
    rw [LieHom.map_lie]
    rfl
  have t : Uni.Sl2 (σ (Uni.se, 0)) (σ (Uni.sf, 0)) (σ (Uni.sh, 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hb]; congr 1
      refine Prod.ext ?_ ?_
      · rw [Uni.g_lie]; refine S.ext' fun i => ?_; fin_cases i <;> simp
      · rw [Uni.g_lie]; refine S.ext' fun i => ?_; fin_cases i <;> simp
    · rw [← hb, ← map_smul]; congr 1
      refine Prod.ext ?_ ?_
      · rw [Uni.g_lie]; refine S.ext' fun i => ?_; fin_cases i <;> simp
      · rw [Uni.g_lie]; refine S.ext' fun i => ?_; fin_cases i <;> simp
    · rw [← hb, ← map_smul]; congr 1
      refine Prod.ext ?_ ?_
      · rw [Uni.g_lie]; refine S.ext' fun i => ?_; fin_cases i <;> simp
      · rw [Uni.g_lie]; refine S.ext' fun i => ?_; fin_cases i <;> simp
  have hcom : ∀ z : Uni.S, σ (0, Uni.se) * σ (z, 0) = σ (z, 0) * σ (0, Uni.se) := by
    intro z
    rw [← sub_eq_zero, ← hb]
    have : (⁅((0, Uni.se) : Uni.g), ((z, 0) : Uni.g)⁆ : Uni.g) = 0 := by
      rw [Uni.g_lie]
      refine Prod.ext ?_ ?_
      · exact Uni.br_zero_left _
      · exact Uni.br_zero_right _
    rw [this, map_zero]
  set n1 : Uni.nn := ⟨(Uni.se, 0), Uni.mem_nn.2 (by simp)⟩ with hn1
  set n2 : Uni.nn := ⟨(0, Uni.se), Uni.mem_nn.2 (by simp)⟩ with hn2
  have r1 : Uni.rhoN n1 = Uni.Xm := by rw [Uni.rhoN_ap]; simp [hn1]
  have r2 : Uni.rhoN n2 = Uni.Ym := by rw [Uni.rhoN_ap]; simp [hn2]
  have hX : ∀ v, σ (Uni.se, 0) (j v) = j (Uni.Xm v) := fun v => by
    rw [← r1]; exact congrArg (fun A : (Fin 3 → ℂ) →ₗ[ℂ] M => A v) (hcomp n1).1
  have hY : ∀ v, σ (0, Uni.se) (j v) = j (Uni.Ym v) := fun v => by
    rw [← r2]; exact congrArg (fun A : (Fin 3 → ℂ) →ₗ[ℂ] M => A v) (hcomp n2).1
  have pX : ∀ m, p (σ (Uni.se, 0) m) = Uni.Xm (p m) := fun m => by
    rw [← r1]; exact congrArg (fun A : M →ₗ[ℂ] (Fin 3 → ℂ) => A m) (hcomp n1).2
  have pY : ∀ m, p (σ (0, Uni.se) m) = Uni.Ym (p m) := fun m => by
    rw [← r2]; exact congrArg (fun A : M →ₗ[ℂ] (Fin 3 → ℂ) => A m) (hcomp n2).2
  obtain ⟨k, l, hkl, hk, hl⟩ := t.key (σ (0, Uni.se)) (hcom _) (hcom _) (j ![1, 0, 0]) (by
    rw [hY, hX]
    have : Uni.Xm (Uni.Ym ![1, 0, 0]) = 0 := by
      rw [Uni.Ym_ap, Uni.Xm_ap]; ext i; fin_cases i <;> simp
    rw [this, map_zero])
  have hk2 : (p k) 0 = 0 := by
    have := pX k
    rw [hk, map_zero, Uni.Xm_ap] at this
    have := congrFun this 1
    simpa using this.symm
  have hl2 : (p l) 0 = 0 := by
    have := pY l
    rw [hl, map_zero, Uni.Ym_ap] at this
    have := congrFun this 2
    simpa using this.symm
  have h1 : p (j ![1, 0, 0]) = ![1, 0, 0] := congrArg (fun A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) => A ![1, 0, 0]) hpj
  rw [hkl, map_add] at h1
  have := congrFun h1 0
  simp [hk2, hl2] at this

end Uni

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := Uni.final
