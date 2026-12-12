import Mathlib

open scoped BigOperators
open PowerSeries

def gregoryInput (n : ℕ) : ℚ := (-1 : ℚ) ^ n / ((n : ℚ) + 1)

noncomputable def gregoryLog : PowerSeries ℚ := PowerSeries.mk gregoryInput

noncomputable def gregorySeries : PowerSeries ℚ := gregoryLog⁻¹ ^ 5

noncomputable def gregoryCoeff (n : ℕ) : ℚ := PowerSeries.coeff n gregorySeries

private theorem gregoryLog_zero : PowerSeries.constantCoeff gregoryLog = 1 := by
  norm_num [gregoryLog, gregoryInput]

theorem gregoryCoeff_zero : gregoryCoeff 0 = 1 := by
  simp [gregoryCoeff, gregorySeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    gregoryLog_zero]

private theorem gregory_derivative :
    gregoryLog * PowerSeries.derivative gregorySeries =
      PowerSeries.C (-5 : ℚ) * (gregorySeries * PowerSeries.derivative gregoryLog) := by
  have hInv : gregoryLog * gregoryLog⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [gregoryLog_zero]; exact one_ne_zero)
  have hFive : PowerSeries.C (-5 : ℚ) = -(5 : PowerSeries ℚ) := by
    rw [map_neg]
    exact congrArg Neg.neg (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 5)
  rw [gregorySeries, PowerSeries.derivative_pow, PowerSeries.derivative_inv', hFive]
  norm_num only
  calc
    _ = -(5 : PowerSeries ℚ) * ((gregoryLog * gregoryLog⁻¹) *
          gregoryLog⁻¹ ^ 5 * PowerSeries.derivative gregoryLog) := by ring
    _ = _ := by rw [hInv, one_mul]

private noncomputable def eulerSeries (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.derivative f * PowerSeries.X

private theorem coeff_eulerSeries (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (eulerSeries f) = PowerSeries.coeff n f * n := by
  cases n with
  | zero => simp [eulerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [eulerSeries, ← pow_one (PowerSeries.X : PowerSeries ℚ),
      PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_derivative]
    norm_cast

private theorem gregory_euler :
    eulerSeries gregorySeries * gregoryLog =
      PowerSeries.C (-5 : ℚ) * (gregorySeries * eulerSeries gregoryLog) := by
  calc
    _ = (gregoryLog * PowerSeries.derivative gregorySeries) * PowerSeries.X := by
      unfold eulerSeries
      ac_rfl
    _ = _ := by rw [gregory_derivative]; simp only [eulerSeries, mul_assoc]

def gregoryWeight (n j : ℕ) : ℚ :=
  ((j : ℚ) + 5 * ((n - j : ℕ) : ℚ)) * gregoryInput (n - j)

theorem gregoryCoeff_recurrence (n : ℕ) :
    (n : ℚ) * gregoryCoeff n =
      -(∑ j ∈ Finset.range n, gregoryWeight n j * gregoryCoeff j) := by
  have h := congrArg (PowerSeries.coeff n) gregory_euler
  change PowerSeries.coeff n (_ * _) = PowerSeries.coeff n (PowerSeries.C (-5 : ℚ) * _) at h
  rw [PowerSeries.coeff_C_mul] at h
  simp only [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_eulerSeries,
    gregoryLog, PowerSeries.coeff_mk] at h
  have hZero : (∑ j ∈ Finset.range (n + 1), gregoryWeight n j * gregoryCoeff j) = 0 := by
    rw [← sub_eq_zero] at h
    rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold gregoryWeight gregoryCoeff
    ring
  rw [Finset.sum_range_succ] at hZero
  have hLast : gregoryWeight n n = n := by norm_num [gregoryWeight, gregoryInput]
  rw [hLast] at hZero
  linarith only [hZero]
