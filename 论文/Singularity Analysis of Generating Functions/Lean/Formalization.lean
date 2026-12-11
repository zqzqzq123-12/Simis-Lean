import Mathlib

namespace PaperExtension

noncomputable def node_n0022_basicSingularity
    (constant exponent z : ℂ) : ℂ :=
  constant * Complex.cpow (1 - z) (-exponent)

end PaperExtension

namespace PaperProgress

theorem basicSingularity_exponent_zero
    (constant z : ℂ) (hz : z ≠ 1) :
    PaperExtension.node_n0022_basicSingularity constant 0 z = constant := by
  simp [PaperExtension.node_n0022_basicSingularity]

end PaperProgress

namespace PaperProgress

theorem basicSingularity_add_constant
    (first second exponent z : ℂ) :
    PaperExtension.node_n0022_basicSingularity
      (first + second) exponent z =
      PaperExtension.node_n0022_basicSingularity first exponent z +
      PaperExtension.node_n0022_basicSingularity second exponent z := by
  simp [PaperExtension.node_n0022_basicSingularity, add_mul]

end PaperProgress

namespace PaperProgress

noncomputable def basicSingularitySeries (constant : ℂ) (order : ℕ) : PowerSeries ℂ :=
  PowerSeries.C constant * (PowerSeries.invOneSubPow ℂ order).val

theorem basicSingularitySeries_coefficient
    (constant : ℂ) (order index : ℕ) (horder : 0 < order) :
    PowerSeries.coeff index (basicSingularitySeries constant order) =
      constant * (Nat.choose (order - 1 + index) (order - 1) : ℂ) := by
  rw [basicSingularitySeries, PowerSeries.coeff_C_mul,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos
      ℂ order horder,
    PowerSeries.coeff_mk]

theorem basicSingularitySeries_denominator
    (constant : ℂ) (order : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ order *
      basicSingularitySeries constant order = PowerSeries.C constant := by
  unfold basicSingularitySeries
  rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  rw [mul_left_comm]
  rw [(PowerSeries.invOneSubPow ℂ order).inv_val]
  simp

end PaperProgress

namespace PaperProgress

theorem doublePole_coefficient_linear_growth
    (constant : ℂ) (index : ℕ) :
    PowerSeries.coeff index (basicSingularitySeries constant 2) =
      constant * (index + 1 : ℕ) := by
  rw [basicSingularitySeries_coefficient constant 2 index (by omega)]
  simp [Nat.choose_one_right, Nat.add_comm]

end PaperProgress

namespace PaperProgress

theorem triplePole_coefficient_quadratic_growth
    (constant : ℂ) (index : ℕ) :
    PowerSeries.coeff index (basicSingularitySeries constant 3) =
      constant * (((index : ℂ) + 1) * ((index : ℂ) + 2) / 2) := by
  rw [basicSingularitySeries_coefficient constant 3 index (by omega)]
  have hchoose :
      ((Nat.choose (index + 2) 2 : ℕ) : ℂ) =
        ((index : ℂ) + 1) * ((index : ℂ) + 2) / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    congrArg (fun x : ℂ => constant * x) hchoose

end PaperProgress

namespace PaperProgress

theorem basicSingularitySeries_polynomial_growth_bound
    (constant : ℂ) (order index : ℕ) (horder : 0 < order) :
    ‖PowerSeries.coeff index
      (basicSingularitySeries constant order)‖ ≤
      ‖constant‖ * (((index + 1) ^ (order - 1) : ℕ) : ℝ) := by
  rw [basicSingularitySeries_coefficient constant order index horder]
  have hchoose : Nat.choose (order - 1 + index) (order - 1) ≤
      (index + 1) ^ (order - 1) := by
    simpa [Nat.add_comm] using
      Nat.choose_add_le_add_one_pow index (order - 1)
  have hreal : ((Nat.choose (order - 1 + index) (order - 1) : ℕ) : ℝ) ≤
      (((index + 1) ^ (order - 1) : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  rw [norm_mul]
  simpa only [RCLike.norm_natCast] using
    mul_le_mul_of_nonneg_left hreal (norm_nonneg constant)

end PaperProgress

namespace PaperProgress

theorem basicSingularitySeries_polynomial_growth_lower
    (constant : ℂ) (order index : ℕ) (horder : 0 < order) :
    ‖constant‖ *
        ((((index + 1) ^ (order - 1) : ℕ) : ℝ) /
          (Nat.factorial (order - 1) : ℝ)) ≤
      ‖PowerSeries.coeff index
        (basicSingularitySeries constant order)‖ := by
  rw [basicSingularitySeries_coefficient constant order index horder]
  have hbound :
      ((((index + (order - 1) + 1 - (order - 1)) ^
          (order - 1) : ℕ) : ℝ) /
          (Nat.factorial (order - 1) : ℝ)) ≤
        (Nat.choose (index + (order - 1)) (order - 1) : ℝ) :=
    by simpa only [Nat.cast_pow] using
      (Nat.pow_le_choose (order - 1) (index + (order - 1)) :
        (((index + (order - 1) + 1 - (order - 1) : ℕ) : ℝ) ^
          (order - 1)) / (Nat.factorial (order - 1) : ℝ) ≤
          (Nat.choose (index + (order - 1)) (order - 1) : ℝ))
  have hindex : index + (order - 1) + 1 - (order - 1) =
      index + 1 := by omega
  rw [hindex] at hbound
  rw [norm_mul]
  simpa only [Nat.add_comm, RCLike.norm_natCast] using
    mul_le_mul_of_nonneg_left hbound (norm_nonneg constant)

end PaperProgress

namespace PaperProgress

theorem simplePole_coefficient_constant
    (constant : ℂ) (index : ℕ) :
    PowerSeries.coeff index (basicSingularitySeries constant 1) =
      constant := by
  rw [basicSingularitySeries_coefficient constant 1 index (by omega)]
  simp

theorem doublePole_coefficient_normalized
    (constant : ℂ) (index : ℕ) :
    PowerSeries.coeff index (basicSingularitySeries constant 2) /
      ((index + 1 : ℕ) : ℂ) = constant := by
  rw [doublePole_coefficient_linear_growth]
  have hnonzero : ((index + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero index
  field_simp [hnonzero]

end PaperProgress

namespace PaperProgress

theorem simple_double_pole_combination_coefficient
    (simple double : ℂ) (index : ℕ) :
    PowerSeries.coeff index
      (basicSingularitySeries simple 1 +
        basicSingularitySeries double 2) =
      simple + double * (index + 1 : ℕ) := by
  simp [simplePole_coefficient_constant,
    doublePole_coefficient_linear_growth]

theorem simple_double_triple_pole_combination_coefficient
    (simple double triple : ℂ) (index : ℕ) :
    PowerSeries.coeff index
      (basicSingularitySeries simple 1 +
        basicSingularitySeries double 2 +
        basicSingularitySeries triple 3) =
      simple + double * (index + 1 : ℕ) +
        triple * (((index : ℂ) + 1) * ((index : ℂ) + 2) / 2) := by
  simp [simplePole_coefficient_constant,
    doublePole_coefficient_linear_growth,
    triplePole_coefficient_quadratic_growth]

end PaperProgress


namespace PaperProgress

theorem doublePole_coefficient_first_difference
    (constant : ℂ) (index : ℕ) :
    PowerSeries.coeff (index + 1)
      (basicSingularitySeries constant 2) -
      PowerSeries.coeff index
        (basicSingularitySeries constant 2) = constant := by
  rw [doublePole_coefficient_linear_growth,
    doublePole_coefficient_linear_growth]
  push_cast
  ring

theorem triplePole_coefficient_second_difference
    (constant : ℂ) (index : ℕ) :
    PowerSeries.coeff (index + 2)
      (basicSingularitySeries constant 3) -
      2 * PowerSeries.coeff (index + 1)
        (basicSingularitySeries constant 3) +
      PowerSeries.coeff index
        (basicSingularitySeries constant 3) = constant := by
  rw [triplePole_coefficient_quadratic_growth,
    triplePole_coefficient_quadratic_growth,
    triplePole_coefficient_quadratic_growth]
  push_cast
  ring

end PaperProgress
