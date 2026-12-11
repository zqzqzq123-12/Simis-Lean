import Mathlib

namespace Derived

theorem planck_scale_from_zero_mode_integral
    (M k r_c : ℝ) (hk : k ≠ 0) :
    2 * M ^ 3 *
        ((1 - Real.exp (-2 * k * Real.pi * r_c)) / (2 * k)) =
      (M ^ 3 / k) * (1 - Real.exp (-2 * k * Real.pi * r_c)) := by
  field_simp [hk]

end Derived

namespace PaperExtension

noncomputable def node_n0004_warpFactor (k y : ℝ) : ℝ :=
  Real.exp (-2 * k * |y|)

theorem node_n0004_warpFactor_positive (k y : ℝ) :
    0 < node_n0004_warpFactor k y := by
  exact Real.exp_pos _

end PaperExtension

namespace Derived

theorem exp_warp_integral (k b : ℝ) (hk : k ≠ 0) :
    (∫ y in (0 : ℝ)..b, Real.exp ((-2 * k) * y)) =
      (1 - Real.exp ((-2 * k) * b)) / (2 * k) := by
  have hc : (-2 * k) ≠ 0 := mul_ne_zero (by norm_num) hk
  rw [intervalIntegral.integral_comp_mul_left Real.exp hc]
  rw [integral_exp]
  simp
  field_simp [hk]
  ring

theorem warp_factor_integral (k b : ℝ) (hk : k ≠ 0) (hb : 0 ≤ b) :
    (∫ y in (0 : ℝ)..b, Real.exp (-2 * k * |y|)) =
      (1 - Real.exp ((-2 * k) * b)) / (2 * k) := by
  have heq :
      (∫ y in (0 : ℝ)..b, Real.exp (-2 * k * |y|)) =
        (∫ y in (0 : ℝ)..b, Real.exp ((-2 * k) * y)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hmem : y ∈ Set.Icc (0 : ℝ) b := by
      simpa [Set.uIcc_of_le hb] using hy
    change Real.exp (-2 * k * |y|) = Real.exp ((-2 * k) * y)
    rw [abs_of_nonneg hmem.1]
  rw [heq]
  exact exp_warp_integral k b hk

theorem planck_scale_from_warp_integral
    (M k r_c : ℝ) (hk : k ≠ 0) (hr : 0 ≤ r_c) :
    2 * M ^ 3 *
      (∫ y in (0 : ℝ)..Real.pi * r_c,
        PaperExtension.node_n0004_warpFactor k y) =
      (M ^ 3 / k) *
        (1 - Real.exp (-2 * k * Real.pi * r_c)) := by
  have hb : 0 ≤ Real.pi * r_c :=
    mul_nonneg (le_of_lt Real.pi_pos) hr
  change 2 * M ^ 3 *
      (∫ y in (0 : ℝ)..Real.pi * r_c,
        Real.exp (-2 * k * |y|)) =
      (M ^ 3 / k) *
        (1 - Real.exp (-2 * k * Real.pi * r_c))
  rw [warp_factor_integral k (Real.pi * r_c) hk hb]
  have hexponent : (-2 * k) * (Real.pi * r_c) =
      -2 * k * Real.pi * r_c := by ring
  rw [hexponent]
  field_simp [hk]

end Derived

namespace PaperProgress

theorem warpFactor_even (k y : ℝ) :
    PaperExtension.node_n0004_warpFactor k (-y) =
      PaperExtension.node_n0004_warpFactor k y := by
  simp [PaperExtension.node_n0004_warpFactor]

end PaperProgress

namespace Derived

theorem planck_scale_infinite_interval_limit
    (M k : ℝ) (hk : 0 < k) :
    Filter.Tendsto
      (fun r : ℝ => (M ^ 3 / k) *
        (1 - Real.exp (-2 * k * Real.pi * r)))
      Filter.atTop (nhds (M ^ 3 / k)) := by
  have hnegative : (-2 * k * Real.pi : ℝ) < 0 := by
    have hpi := Real.pi_pos
    nlinarith
  have hexp : Filter.Tendsto
      (fun r : ℝ => Real.exp ((-2 * k * Real.pi) * r))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg hnegative)
  have hlimit := (hexp.const_sub 1).const_mul (M ^ 3 / k)
  simpa [mul_assoc] using hlimit

end Derived

namespace Derived

theorem planck_scale_monotone_in_brane_separation
    (M k firstRadius secondRadius : ℝ)
    (hM : 0 ≤ M) (hk : 0 < k)
    (horder : firstRadius ≤ secondRadius) :
    (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * firstRadius)) ≤
    (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * secondRadius)) := by
  have hcoefficient : 0 ≤ M ^ 3 / k :=
    div_nonneg (pow_nonneg hM _) (le_of_lt hk)
  have hexponent :
      -2 * k * Real.pi * secondRadius ≤
        -2 * k * Real.pi * firstRadius := by
    have hfactor : -2 * k * Real.pi ≤ 0 := by
      nlinarith [mul_pos hk Real.pi_pos]
    convert mul_le_mul_of_nonpos_left horder hfactor using 1
  have hexp := Real.exp_le_exp.mpr hexponent
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left hexp 1) hcoefficient

end Derived

namespace Derived

theorem planck_scale_bounded_by_infinite_interval
    (M k radius : ℝ) (hM : 0 ≤ M) (hk : 0 < k) :
    (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * radius)) ≤ M ^ 3 / k := by
  have hcoefficient : 0 ≤ M ^ 3 / k :=
    div_nonneg (pow_nonneg hM _) (le_of_lt hk)
  have hexp : 0 ≤ Real.exp (-2 * k * Real.pi * radius) :=
    le_of_lt (Real.exp_pos _)
  nlinarith

end Derived

namespace Derived

theorem planck_scale_warp_integral_at_infinite_radius
    (M k : ℝ) (hk : 0 < k) :
    Filter.Tendsto
      (fun radius : ℝ => 2 * M ^ 3 *
        ∫ y in (0 : ℝ)..Real.pi * radius,
          PaperExtension.node_n0004_warpFactor k y)
      Filter.atTop (nhds (M ^ 3 / k)) := by
  have hevent : ∀ᶠ radius : ℝ in Filter.atTop, 0 ≤ radius :=
    Filter.eventually_ge_atTop 0
  have hlimit := planck_scale_infinite_interval_limit M k hk
  apply hlimit.congr'
  filter_upwards [hevent] with radius hradius
  exact (planck_scale_from_warp_integral M k radius hk.ne' hradius).symm

end Derived

namespace Derived

theorem planck_scale_between_zero_and_limit
    (M k radius : ℝ) (hM : 0 ≤ M) (hk : 0 < k)
    (hradius : 0 ≤ radius) :
    0 ≤ (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * radius)) ∧
    (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * radius)) ≤ M ^ 3 / k := by
  constructor
  · have hcoefficient : 0 ≤ M ^ 3 / k :=
      div_nonneg (pow_nonneg hM _) (le_of_lt hk)
    have hexponent : -2 * k * Real.pi * radius ≤ 0 := by
      nlinarith [mul_nonneg (mul_nonneg (le_of_lt hk)
        (le_of_lt Real.pi_pos)) hradius]
    have hexp : Real.exp (-2 * k * Real.pi * radius) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr hexponent
    exact mul_nonneg hcoefficient (sub_nonneg.mpr hexp)
  · exact planck_scale_bounded_by_infinite_interval M k radius hM hk

end Derived

namespace Derived

theorem planck_scale_strictly_increases_with_brane_separation
    (M k firstRadius secondRadius : ℝ)
    (hM : 0 < M) (hk : 0 < k)
    (horder : firstRadius < secondRadius) :
    (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * firstRadius)) <
    (M ^ 3 / k) *
      (1 - Real.exp (-2 * k * Real.pi * secondRadius)) := by
  have hcoefficient : 0 < M ^ 3 / k :=
    div_pos (pow_pos hM _) hk
  have hnegative : -2 * k * Real.pi < 0 := by
    nlinarith [mul_pos hk Real.pi_pos]
  have hargument :
      -2 * k * Real.pi * secondRadius <
        -2 * k * Real.pi * firstRadius := by
    exact mul_lt_mul_of_neg_left horder hnegative
  have hexp := Real.exp_lt_exp.mpr hargument
  apply mul_lt_mul_of_pos_left _ hcoefficient
  linarith

end Derived
