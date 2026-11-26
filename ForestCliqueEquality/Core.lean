import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

open scoped BigOperators

namespace ForestCliqueEquality

section Bilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The restriction of the quadratic form to the orthogonal complement of a
positive vector is nonpositive. This is the restriction used in Section 2. -/
def NonposOnOrthogonal (B : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ x y, 0 < B x x → B x y = 0 → B y y ≤ 0

/-- The rank-one defect of the bilinear form is nonnegative on the diagonal. -/
theorem gram_defect_nonneg (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (horth : NonposOnOrthogonal B)
    {x : V} (hx : 0 < B x x) (y : V) :
    0 ≤ (B x y)^2 - B x x * B y y := by
  let c := B x y / B x x
  have hcancel : c * B x x = B x y := div_mul_cancel₀ _ hx.ne'
  have hz : B x (y - c • x) = 0 := by
    rw [LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_right, hcancel, sub_self]
  have h := horth x (y - c • x) hx hz
  simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at h
  rw [hsym y x, hcancel] at h
  have hle : B y y ≤ c * B x y := by linarith
  have hm := mul_le_mul_of_nonneg_left hle hx.le
  calc
    0 ≤ B x x * (c * B x y) - B x x * B y y := sub_nonneg.mpr hm
    _ = (B x y)^2 - B x x * B y y := by rw [← mul_assoc, mul_comm (B x x) c, hcancel]; ring

/-- Equality in reverse Cauchy--Schwarz is proportionality of the induced
linear functionals, including when the form is singular. -/
theorem gram_eq_iff (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (horth : NonposOnOrthogonal B)
    {x : V} (hx : 0 < B x x) (y : V) :
    (B x y)^2 = B x x * B y y ↔
      ∀ z, B y z = (B x y / B x x) * B x z := by
  constructor
  · intro heq z
    have hpoly (t : ℝ) :
        0 ≤ ((B x z)^2 - B x x * B z z) * (t * t) +
          (2 * (B x y * B x z - B x x * B y z)) * t + 0 := by
      have h := gram_defect_nonneg B hsym horth hx (t • z + y)
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at h
      rw [hsym z y] at h
      linarith only [show
        (t * B x z + B x y)^2 -
          B x x * (t * (t * B z z) + t * B y z + (t * B y z + B y y)) =
        ((B x z)^2 - B x x * B z z) * (t * t) +
          (2 * (B x y * B x z - B x x * B y z)) * t + 0 by linear_combination heq, h]
    have hdisc := discrim_le_zero hpoly
    simp only [discrim, mul_zero, sub_zero] at hdisc
    have hc : B x y * B x z - B x x * B y z = 0 := by
      nlinarith only [hdisc, sq_nonneg (B x y * B x z - B x x * B y z)]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hx.ne').mpr
    nlinarith only [hc]
  · intro h
    have he := h y
    have he' := congrArg (fun r : ℝ => B x x * r) he
    field_simp [hx.ne'] at he'
    nlinarith only [he']

end Bilinear

section Dual

variable {ι : Type*} [Fintype ι]

/-- The diagonal rescaling of the quadratic form in Section 2. -/
noncomputable def scaledQuad (H : Matrix ι ι ℝ) (a w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (H i j / (a i * a j)) * (w i * w j)

/-- Positive diagonal rescalings with the normalized quadratic upper bound. -/
def Admissible (H : Matrix ι ι ℝ) (a : ι → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
    scaledQuad H a w ≤ (∑ i, w i)^2

/-- Closure of admissible rescalings under coordinatewise geometric interpolation. -/
theorem admissible_geom (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    {a b : ι → ℝ} (ha : Admissible H a) (hb : Admissible H b)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Admissible H (fun i => a i ^ (1 - t) * b i ^ t) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  let c (i : ι) := a i ^ (1 - t) * b i ^ t
  have hc (i : ι) : 0 < c i :=
    mul_pos (Real.rpow_pos_of_pos (ha.1 i) _) (Real.rpow_pos_of_pos (hb.1 i) _)
  refine ⟨hc, ?_⟩
  intro w hw
  have hterm (i j : ι) :
      (H i j / (c i * c j)) * (w i * w j) ≤
        (1-t) * ((H i j / (a i * a j)) * (w i * w j)) +
        t * ((H i j / (b i * b j)) * (w i * w j)) := by
    have hapos := mul_pos (ha.1 i) (ha.1 j)
    have hbpos := mul_pos (hb.1 i) (hb.1 j)
    have hden : c i * c j = (a i * a j) ^ (1-t) * (b i * b j) ^ t := by
      unfold c
      rw [Real.mul_rpow (ha.1 i).le (ha.1 j).le, Real.mul_rpow (hb.1 i).le (hb.1 j).le]
      ring
    have hrecip := Real.geom_mean_le_arith_mean2_weighted hs ht
      (inv_nonneg.mpr hapos.le) (inv_nonneg.mpr hbpos.le) (show 1-t+t=1 by ring)
    rw [Real.inv_rpow hapos.le, Real.inv_rpow hbpos.le, ← mul_inv,
      ← hden] at hrecip
    have hmul := mul_le_mul_of_nonneg_left hrecip (mul_nonneg (hH i j) (mul_nonneg (hw i) (hw j)))
    convert hmul using 1 <;> simp only [div_eq_mul_inv] <;> ring
  change scaledQuad H c w ≤ _
  calc
    scaledQuad H c w ≤ ∑ i, ∑ j, ((1-t) * ((H i j / (a i * a j)) * (w i * w j)) +
        t * ((H i j / (b i * b j)) * (w i * w j))) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (1-t) * scaledQuad H a w + t * scaledQuad H b w := by
      simp only [scaledQuad, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1-t) * (∑ i, w i)^2 + t * (∑ i, w i)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (ha.2 w hw) hs)
        (mul_le_mul_of_nonneg_left (hb.2 w hw) ht)
    _ = _ := by ring

/-- The objective in the dual representation of a degree factor. -/
def objective (ℓ a : ι → ℝ) (d : ℕ) : ℝ := ∑ i, ℓ i * a i ^ d

/-- The algebraic comparison used when removing a leaf of a forest.
The result uses an arbitrary lower bound on the degree-d dual objective. -/
theorem leaf_objective_ge (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    {a b : ι → ℝ} (ha : Admissible H a) (hb : Admissible H b)
    (ℓ : ι → ℝ) (n : ℕ) {s L : ℝ} (hs : 0 ≤ s)
    (hL : ∀ c, Admissible H c → L ≤ objective ℓ c (n+1)) :
    s * L ≤ objective (fun i => ℓ i * (s * b i)) a n := by
  let t : ℝ := (1 : ℝ) / ((n : ℝ)+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    unfold t
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let c (i : ι) := a i ^ (1-t) * b i ^ t
  have hc : Admissible H c := admissible_geom H hH ha hb ht ht'
  have hpower (i : ι) : c i ^ (n+1) = a i ^ n * b i := by
    unfold c
    rw [mul_pow, ← Real.rpow_mul_natCast (ha.1 i).le, ← Real.rpow_mul_natCast (hb.1 i).le]
    push_cast
    have ht₁ : (1-t)*((n:ℝ)+1) = (n:ℝ) := by dsimp [t]; field_simp; ring
    have ht₂ : t*((n:ℝ)+1) = 1 := by dsimp [t]; field_simp
    rw [ht₁, ht₂, Real.rpow_natCast, Real.rpow_one]
  calc
    s * L ≤ s * objective ℓ c (n+1) := mul_le_mul_of_nonneg_left (hL c hc) hs
    _ = objective (fun i => ℓ i * (s * b i)) a n := by
      simp only [objective, Finset.mul_sum, hpower]
      apply Finset.sum_congr rfl
      intro i _
      ring

end Dual

end ForestCliqueEquality
