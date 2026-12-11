import Mathlib

namespace PaperExtension

def node_n0001_isIntegralCurve
    (vectorField trajectory : ℝ → ℝ)
    (initialValue : ℝ) : Prop :=
  trajectory 0 = initialValue ∧
    ∀ t, HasDerivAt trajectory (vectorField (trajectory t)) t

end PaperExtension

namespace PaperProgress

theorem affineTrajectory_isIntegralCurve
    (velocity initialValue : ℝ) :
    PaperExtension.node_n0001_isIntegralCurve
      (fun _ => velocity)
      (fun t => initialValue + velocity * t) initialValue := by
  constructor
  · simp
  · intro t
    convert (hasDerivAt_const t initialValue).add
      ((hasDerivAt_id t).const_mul velocity) using 1 <;> first | rfl | simp

end PaperProgress

namespace PaperProgress

theorem affineTrajectory_timeShift
    (velocity initialValue shift time : ℝ) :
    initialValue + velocity * (shift + time) =
      (initialValue + velocity * shift) + velocity * time := by
  ring

end PaperProgress

namespace PaperProgress

theorem constantVectorField_integralCurve_unique
    (velocity initialValue : ℝ) (trajectory : ℝ → ℝ)
    (hcurve : PaperExtension.node_n0001_isIntegralCurve
      (fun _ => velocity) trajectory initialValue) :
    trajectory = fun t => initialValue + velocity * t := by
  let difference : ℝ → ℝ := fun t => trajectory t - velocity * t
  have hderiv (t : ℝ) : HasDerivAt difference 0 t := by
    have htrajectory := hcurve.2 t
    have hlinear := (hasDerivAt_id t).const_mul velocity
    convert htrajectory.sub hlinear using 1
    · funext u
      simp [difference]
    · simp
  have hdifferentiable : Differentiable ℝ difference :=
    fun t => (hderiv t).differentiableAt
  have hzero (t : ℝ) : deriv difference t = 0 := (hderiv t).deriv
  funext t
  have hconstant := is_const_of_deriv_eq_zero
    hdifferentiable hzero 0 t
  dsimp [difference] at hconstant
  simp only [hcurve.1, mul_zero, sub_zero] at hconstant
  linarith

end PaperProgress

namespace PaperProgress

theorem linearVectorField_exponentialCurve
    (rate initialValue : ℝ) :
    PaperExtension.node_n0001_isIntegralCurve
      (fun value => rate * value)
      (fun time => initialValue * Real.exp (rate * time))
      initialValue := by
  constructor
  · simp
  · intro time
    have hlinear : HasDerivAt (fun t : ℝ => rate * t) rate time := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id time).const_mul rate
    have hexp : HasDerivAt
        (fun t : ℝ => Real.exp (rate * t))
        (Real.exp (rate * time) * rate) time := hlinear.exp
    convert hexp.const_mul initialValue using 1 <;> ring

end PaperProgress

namespace PaperProgress

theorem linearVectorField_integralCurve_unique
    (rate initialValue : ℝ) (trajectory : ℝ → ℝ)
    (hcurve : PaperExtension.node_n0001_isIntegralCurve
      (fun value => rate * value) trajectory initialValue) :
    trajectory = fun time => initialValue * Real.exp (rate * time) := by
  let difference : ℝ → ℝ :=
    fun time => trajectory time * Real.exp (-rate * time)
  have hderiv (time : ℝ) : HasDerivAt difference 0 time := by
    have hlinear : HasDerivAt
        (fun t : ℝ => -rate * t) (-rate) time := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id time).const_mul (-rate)
    have hexp : HasDerivAt
        (fun t : ℝ => Real.exp (-rate * t))
        (Real.exp (-rate * time) * (-rate)) time := hlinear.exp
    convert (hcurve.2 time).mul hexp using 1
    ring
  have hdifferentiable : Differentiable ℝ difference :=
    fun time => (hderiv time).differentiableAt
  have hzero (time : ℝ) : deriv difference time = 0 :=
    (hderiv time).deriv
  funext time
  have hconstant := is_const_of_deriv_eq_zero
    hdifferentiable hzero 0 time
  dsimp [difference] at hconstant
  simp only [hcurve.1, mul_zero, neg_zero, Real.exp_zero, mul_one] at hconstant
  have harg : -rate * time = -(rate * time) := by ring
  rw [harg, Real.exp_neg] at hconstant
  field_simp [Real.exp_ne_zero] at hconstant
  linarith

end PaperProgress

namespace PaperProgress

theorem linearVectorField_flow_composition
    (rate initialValue firstTime secondTime : ℝ) :
    initialValue * Real.exp (rate * (firstTime + secondTime)) =
      (initialValue * Real.exp (rate * firstTime)) *
        Real.exp (rate * secondTime) := by
  rw [mul_add, Real.exp_add]
  ring

end PaperProgress

namespace PaperProgress

theorem any_linear_integral_curve_flow_composition
    (rate initialValue : ℝ) (trajectory : ℝ → ℝ)
    (hcurve : PaperExtension.node_n0001_isIntegralCurve
      (fun value => rate * value) trajectory initialValue)
    (firstTime secondTime : ℝ) :
    trajectory (firstTime + secondTime) =
      trajectory firstTime * Real.exp (rate * secondTime) := by
  rw [linearVectorField_integralCurve_unique rate initialValue trajectory hcurve]
  exact linearVectorField_flow_composition rate initialValue
    firstTime secondTime

end PaperProgress
