import Target
import GregoryCertificate

private theorem gregoryCertificate_sound (n : ℕ) (hbound : n ≤ 114) :
    gregoryCoeff n = gregoryCertificateCoeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [gregoryCoeff_zero, gregoryCertificateCoeff_zero]
    have hSum :
        (∑ j ∈ Finset.range n, gregoryWeight n j * gregoryCoeff j) =
          ∑ j ∈ Finset.range n, gregoryWeight n j * gregoryCertificateCoeff j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      rw [ih j hjn (by omega)]
    have hrow := gregoryCertificateRow n hn hbound
    rw [gregoryCertificateSum_eq] at hrow
    have hactual := gregoryCoeff_recurrence n
    rw [hSum, ← hrow] at hactual
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hn)) hactual

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change ∀ order : ℕ, 5 ≤ order →
    ∃ start : ℕ,
      IsLeast {k : ℕ | 0 < k ∧ ∀ n : ℕ, k ≤ n →
        0 < (-1 : ℚ) ^ (n - 1) *
          PowerSeries.coeff n (gregoryLog⁻¹ ^ order)} start ∧
      (47 / 100 : ℚ) * (3 : ℚ) ^ order < (start : ℚ) ∧
      (start : ℚ) < (477 / 1000 : ℚ) * (3 : ℚ) ^ order at h
  obtain ⟨start, hleast, hlo, hhi⟩ := h 5 le_rfl
  have hLower : 114 < start := by
    have : (114 : ℚ) < (start : ℚ) :=
      lt_trans (by norm_num : (114 : ℚ) < 47 / 100 * 3 ^ (5 : ℕ)) hlo
    exact_mod_cast this
  have hUpper : start < 116 := by
    have : (start : ℚ) < (116 : ℚ) :=
      lt_trans hhi (by norm_num : (477 / 1000 : ℚ) * 3 ^ (5 : ℕ) < 116)
    exact_mod_cast this
  have hStart : start = 115 := by omega
  subst start
  have hEarlier : 113 ∈ {k : ℕ | 0 < k ∧ ∀ n : ℕ, k ≤ n →
      0 < (-1 : ℚ) ^ (n - 1) * gregoryCoeff n} := by
    refine ⟨by decide, ?_⟩
    intro n hn
    rcases (show n = 113 ∨ n = 114 ∨ 115 ≤ n by omega) with rfl | rfl | hn
    · rw [gregoryCertificate_sound 113 (by decide)]
      norm_num only [Nat.reduceSub, even_two, Even.neg_pow, one_pow, one_mul]
      exact gregoryCertificateCoeff_113
    · rw [gregoryCertificate_sound 114 (by decide)]
      have hSign : (-1 : ℚ) ^ (114 - 1 : ℕ) = -1 := by norm_num
      rw [hSign, neg_one_mul]
      exact neg_pos.mpr gregoryCertificateCoeff_114
    · exact hleast.1.2 n hn
  exact (by decide : ¬ (115 : ℕ) ≤ 113) (hleast.2 hEarlier)
