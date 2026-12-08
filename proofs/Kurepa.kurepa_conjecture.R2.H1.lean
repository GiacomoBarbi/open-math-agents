import OMAReductions.R_Kurepa_kurepa_conjecture_R2
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Strict derangement remainder bounds from the integral Taylor formula for `exp (-t)`. -/
open scoped Interval BigOperators
open Set

private theorem derangement_taylor_sum (m : ℕ) :
    (numDerangements m : ℝ) =
      (m.factorial : ℝ) * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / k.factorial := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (numDerangements_sum m)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac := congrArg (fun n : ℕ => (n : ℝ))
    (Nat.factorial_mul_ascFactorial k (m - k))
  rw [Nat.add_sub_of_le hkm, Nat.cast_mul] at hfac
  rw [← hfac]
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem derangement_integral (m : ℕ) (hm : Even m) :
    (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) =
      ∫ t in (0 : ℝ)..1, Real.exp (-t) * (1 - t) ^ m := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have smooth (n : ℕ) : ContDiff ℝ n f := by
    dsimp [f]
    fun_prop
  have endpoints : (0 : ℝ) < 1 := zero_lt_one
  have deriv (n : ℕ) (t : ℝ) (ht : t ∈ [[(0 : ℝ), 1]]) :
      iteratedDerivWithin n f [[(0 : ℝ), 1]] t = (-1 : ℝ) ^ n * Real.exp (-t) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc endpoints.ne)
      (smooth n).contDiffAt ht]
    simpa [f, neg_one_mul] using
      congrFun (iteratedDeriv_exp_const_mul n (-1)) t
  have poly :
      taylorWithinEval f m [[(0 : ℝ), 1]] 0 1 =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / k.factorial := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv k 0 (left_mem_uIcc)]
    simp [div_eq_mul_inv, mul_comm]
  have remainder := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := 1) (n := m)
    (smooth (m + 1)).contDiffOn
  rw [poly] at remainder
  have sign : (-1 : ℝ) ^ (m + 1) = -1 := by
    rw [pow_succ, hm.neg_one_pow, one_mul]
  have integrand :
      (∫ t in (0 : ℝ)..1, ((1 - t) ^ m / m.factorial) •
        iteratedDerivWithin (m + 1) f [[(0 : ℝ), 1]] t) =
      ∫ t in (0 : ℝ)..1, (-(m.factorial : ℝ)⁻¹) * (Real.exp (-t) * (1 - t) ^ m) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [deriv _ _ ht, sign, smul_eq_mul]
    ring
  rw [integrand, intervalIntegral.integral_const_mul] at remainder
  change Real.exp (-1) - _ = _ at remainder
  rw [derangement_taylor_sum]
  have hm0 : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp at remainder
  linarith

private theorem integral_one_sub_pow (m : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ m) = 1 / ((m : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ m) 1]
  simp [integral_pow]

theorem OMA.solution :
    OMA.R_Kurepa_kurepa_conjecture_R2.H1 := by
  intro m _ hm
  rw [derangement_integral m hm, ← integral_one_sub_pow m]
  have lower : 1 / ((m : ℝ) + 2) = ∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1) := by
    rw [integral_one_sub_pow]
    push_cast
    ring
  rw [lower]
  have exp_bounds (t : ℝ) (ht : 0 < t) : 1 - t < Real.exp (-t) ∧ Real.exp (-t) < 1 := by
    constructor
    · simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
    · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have middle : Continuous (fun t : ℝ => Real.exp (-t) * (1 - t) ^ m) := by fun_prop
  have power (n : ℕ) : Continuous (fun t : ℝ => (1 - t) ^ n) := by fun_prop
  constructor
  · refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (power (m + 1)).continuousOn middle.continuousOn ?_ ?_
    · intro t ht
      simpa only [pow_succ'] using
        mul_le_mul_of_nonneg_right (exp_bounds t ht.1).1.le
          (pow_nonneg (sub_nonneg.mpr ht.2) m)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simpa only [pow_succ'] using
        mul_lt_mul_of_pos_right (exp_bounds (1 / 2) (by norm_num)).1
          (pow_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) m)
  · refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one middle.continuousOn (power m).continuousOn ?_ ?_
    · intro t ht
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (exp_bounds t ht.1).2.le
          (pow_nonneg (sub_nonneg.mpr ht.2) m)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right (exp_bounds (1 / 2) (by norm_num)).2
          (pow_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) m)
