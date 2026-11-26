import ForestCliqueEquality.Primal
import Mathlib.Analysis.Matrix.Spectrum

open scoped BigOperators Matrix

namespace ForestCliqueEquality

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A quadratic form dominated by one squared linear functional has at
most one positive direction. -/
theorem orthogonal_of_rank_one_majorant (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ z, B z z ≤ (f z)^2) : NonposOnOrthogonal B := by
  intro x y hx hxy
  by_contra! hy
  have h1 := hf (f y • x - f x • y)
  have h2 := mul_pos (hx.trans_le (hf x)) hy
  have h3 := mul_nonneg (sq_nonneg (f y)) hx.le
  have hyx : B y x = 0 := (hB y x).trans hxy
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hxy, hyx, mul_zero, zero_sub, sub_zero] at h1
  nlinarith only [h1, h2, h3]

end Forms

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Exactly one positive eigenvalue in the complete indexed spectrum. -/
def OnePositiveEigenvalue {H : Matrix C C ℝ} (hS : H.IsHermitian) : Prop :=
  ∃ i, 0 < hS.eigenvalues i ∧ ∀ j, j ≠ i → hS.eigenvalues j ≤ 0

omit [Fintype C] [DecidableEq C] in
theorem symmetric_entries_of_hermitian {H : Matrix C C ℝ} (hS : H.IsHermitian) :
    ∀ i j, H i j = H j i := by
  intro i j
  have h := congrFun (congrFun hS.eq i) j
  simpa [Matrix.conjTranspose_apply] using h.symm

private noncomputable def spectralCoordinates {H : Matrix C C ℝ} (hS : H.IsHermitian) :
    (C → ℝ) →ₗ[ℝ] (C → ℝ) :=
  Matrix.mulVecLin (star (hS.eigenvectorUnitary : Matrix C C ℝ))

private theorem spectral_quad {H : Matrix C C ℝ} (hS : H.IsHermitian) (x : C → ℝ) :
    H.toBilin' x x = ∑ i, hS.eigenvalues i * (spectralCoordinates hS x i)^2 := by
  let U : Matrix C C ℝ := hS.eigenvectorUnitary
  have hdecomp : H = U * Matrix.diagonal hS.eigenvalues * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hS.spectral_theorem
  change H.toBilin' x x = ∑ i, hS.eigenvalues i * ((star U *ᵥ x) i)^2
  rw [Matrix.toBilin'_apply']
  conv_lhs => rw [hdecomp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have htrans : x ᵥ* U = star U *ᵥ x := by
    funext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [htrans]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The paper's spectral hypothesis implies the bilinear hypothesis in the forest proof. -/
theorem orthogonal_of_one_positive {H : Matrix C C ℝ} (hS : H.IsHermitian)
    (hpos : OnePositiveEigenvalue hS) : NonposOnOrthogonal H.toBilin' := by
  obtain ⟨p, hp, hrest⟩ := hpos
  let f : (C → ℝ) →ₗ[ℝ] ℝ :=
    Real.sqrt (hS.eigenvalues p) • ((LinearMap.proj p).comp (spectralCoordinates hS))
  refine orthogonal_of_rank_one_majorant H.toBilin'
    (bilin_symm H (symmetric_entries_of_hermitian hS)) f ?_
  intro z
  have hpValue : (f z)^2 = hS.eigenvalues p * (spectralCoordinates hS z p)^2 := by
    simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
      mul_pow, Real.sq_sqrt hp.le]
  rw [hpValue, spectral_quad hS z]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  have hneg : (∑ i ∈ Finset.univ.erase p,
      hS.eigenvalues i * (spectralCoordinates hS z i)^2) ≤ 0 :=
    Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (hrest i (Finset.mem_erase.mp hi).1) (sq_nonneg _)
  linarith

/-- The primal inequality with the matrix spectrum appearing in the paper. -/
theorem forest_primal_bound_spectral [Nonempty C] (H : Matrix C C ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (hrow : ∀ i, ∃ j, 0 < H i j)
    (hS : H.IsHermitian) (hpos : OnePositiveEigenvalue hS)
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ) (hw : ∀ v i, 0 < w v i) :
    g.degreeProduct (primalFactor H) w ≤ g.partition H w :=
  forest_primal_bound H hH hrow (symmetric_entries_of_hermitian hS)
    (orthogonal_of_one_positive hS hpos) g w hw


/-- A nonnegative matrix with a positive eigenvalue has rank one exactly
when it is a nonnegative symmetric outer product. -/
theorem rank_one_iff_outer {H : Matrix C C ℝ} (hS : H.IsHermitian)
    (hpos : OnePositiveEigenvalue hS) (hn : ∀ i j, 0 ≤ H i j) :
    H.rank = 1 ↔
      ∃ a : C → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ i j, H i j = a i * a j := by
  classical
  obtain ⟨p, hp, _⟩ := hpos
  let E := {i // hS.eigenvalues i ≠ 0}
  let e : E := ⟨p, hp.ne'⟩
  have hc : H.rank = Fintype.card E := hS.rank_eq_card_non_zero_eigs
  constructor
  · intro hr
    have hc1 : Fintype.card E = 1 := hc.symm.trans hr
    have hsame : ∀ a b : E, a = b := (Fintype.card_le_one_iff).mp hc1.le
    have hz (i : C) (hi : i ≠ p) : hS.eigenvalues i = 0 := by
      by_contra! he
      exact hi (congrArg Subtype.val (hsame ⟨i, he⟩ e))
    let f : (C → ℝ) →ₗ[ℝ] ℝ :=
      Real.sqrt (hS.eigenvalues p) • ((LinearMap.proj p).comp (spectralCoordinates hS))
    have hq (z : C → ℝ) : H.toBilin' z z = (f z)^2 := by
      rw [spectral_quad hS z, Finset.sum_eq_single p]
      · simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          smul_eq_mul, mul_pow, Real.sq_sqrt hp.le]
      · intro i _ hi
        rw [hz i hi, zero_mul]
      · simp
    have hb (x y : C → ℝ) : H.toBilin' x y = f x * f y := by
      have h := hq (x+y)
      simp only [map_add, LinearMap.add_apply] at h
      rw [bilin_symm H (symmetric_entries_of_hermitian hS) y x, hq x, hq y] at h
      nlinarith only [h]
    refine ⟨fun i => |f (Pi.single i 1)|, fun i => abs_nonneg _, ?_⟩
    intro i j
    have h := hb (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.toBilin'_single] at h
    rw [← abs_mul, ← h, abs_of_nonneg (hn i j)]
  · rintro ⟨a, _, ha⟩
    have he : H = Matrix.vecMulVec a a := by
      ext i j
      exact ha i j
    have hlo : 1 ≤ H.rank := by
      letI : Nonempty E := ⟨e⟩
      rw [hc]
      exact Fintype.card_pos
    exact le_antisymm (he ▸ Matrix.rank_vecMulVec_le a a) hlo

end ForestCliqueEquality
