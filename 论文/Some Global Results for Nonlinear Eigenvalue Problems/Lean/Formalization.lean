import Mathlib

namespace NonlinearEigenvalue

def IsSolution {Parameter Space : Type*}
    (G : Parameter → Space → Space) (parameter : Parameter)
    (point : Space) : Prop :=
  point = G parameter point

theorem trivial_solution_branch
    {Parameter Space : Type*} [Zero Space]
    (G : Parameter → Space → Space)
    (hzero : ∀ parameter, G parameter 0 = 0)
    (parameter : Parameter) :
    IsSolution G parameter 0 := by
  unfold IsSolution
  exact (hzero parameter).symm

end NonlinearEigenvalue

namespace PaperExtension

def node_n0002_fixedPointResidual
    {Parameter Space : Type*} [Sub Space]
    (operator : Parameter → Space → Space)
    (parameter : Parameter) (point : Space) : Space :=
  point - operator parameter point

end PaperExtension

namespace PaperProgress

theorem residual_zero_iff_solution
    {Parameter Space : Type*} [AddGroup Space]
    (operator : Parameter → Space → Space)
    (parameter : Parameter) (point : Space) :
    PaperExtension.node_n0002_fixedPointResidual operator parameter point = 0 ↔
      NonlinearEigenvalue.IsSolution operator parameter point := by
  simp [PaperExtension.node_n0002_fixedPointResidual,
    NonlinearEigenvalue.IsSolution, sub_eq_zero]

end PaperProgress

namespace PaperProgress

theorem trivialSolution_has_zeroResidual
    {Parameter Space : Type*} [AddGroup Space]
    (operator : Parameter → Space → Space)
    (hzero : ∀ parameter, operator parameter 0 = 0)
    (parameter : Parameter) :
    PaperExtension.node_n0002_fixedPointResidual
      operator parameter (0 : Space) = 0 := by
  simp [PaperExtension.node_n0002_fixedPointResidual, hzero]

end PaperProgress

namespace PaperProgress

theorem contractive_parameter_has_unique_solution
    {Parameter Space : Type*} [NormedAddCommGroup Space]
    (operator : Parameter → Space → Space) (parameter : Parameter)
    (contraction : ℝ) (hcontraction : contraction < 1)
    (hcontractive : ∀ first second,
      ‖operator parameter first - operator parameter second‖ ≤
        contraction * ‖first - second‖)
    (first second : Space)
    (hfirst : NonlinearEigenvalue.IsSolution operator parameter first)
    (hsecond : NonlinearEigenvalue.IsSolution operator parameter second) :
    first = second := by
  have hbound : ‖first - second‖ ≤
      contraction * ‖first - second‖ := by
    calc
      ‖first - second‖ =
          ‖operator parameter first - operator parameter second‖ := by
            rw [← hfirst, ← hsecond]
      _ ≤ contraction * ‖first - second‖ :=
        hcontractive first second
  have hzero : ‖first - second‖ = 0 := by
    have hnonneg := norm_nonneg (first - second)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end PaperProgress

namespace PaperProgress

theorem contractive_parameter_exists_unique_solution
    {Parameter Space : Type*} [MetricSpace Space]
    [CompleteSpace Space] [Nonempty Space]
    (operator : Parameter → Space → Space) (parameter : Parameter)
    (constant : NNReal)
    (hcontractive : ContractingWith constant (operator parameter)) :
    ∃! point : Space, NonlinearEigenvalue.IsSolution operator parameter point := by
  let point := ContractingWith.fixedPoint (operator parameter) hcontractive
  refine ⟨point, ?_, ?_⟩
  · exact hcontractive.fixedPoint_isFixedPt.eq.symm
  · intro other hother
    exact hcontractive.fixedPoint_unique hother.symm

end PaperProgress

namespace PaperProgress

theorem contractive_solution_error_le_residual
    {Parameter Space : Type*} [NormedAddCommGroup Space]
    (operator : Parameter → Space → Space) (parameter : Parameter)
    (contraction : ℝ) (hcontraction : contraction < 1)
    (hcontractive : ∀ first second,
      ‖operator parameter first - operator parameter second‖ ≤
        contraction * ‖first - second‖)
    (solution approximation : Space)
    (hsolution : NonlinearEigenvalue.IsSolution operator parameter solution) :
    ‖approximation - solution‖ ≤
      ‖PaperExtension.node_n0002_fixedPointResidual
        operator parameter approximation‖ / (1 - contraction) := by
  have hpositive : 0 < 1 - contraction := by linarith
  have htriangle :
      ‖approximation - solution‖ ≤
        ‖approximation - operator parameter approximation‖ +
          ‖operator parameter approximation - operator parameter solution‖ := by
    calc
      ‖approximation - solution‖ =
          ‖(approximation - operator parameter approximation) +
            (operator parameter approximation - operator parameter solution)‖ := by
              rw [← hsolution]
              congr 1
              abel
      _ ≤ _ := norm_add_le _ _
  have hbound := hcontractive approximation solution
  unfold PaperExtension.node_n0002_fixedPointResidual
  apply (le_div_iff₀ hpositive).mpr
  nlinarith

end PaperProgress

namespace PaperProgress

theorem nontrivial_solution_precludes_contraction
    {Parameter Space : Type*} [NormedAddCommGroup Space]
    (operator : Parameter → Space → Space) (parameter : Parameter)
    (hzero : operator parameter 0 = 0)
    (point : Space) (hnonzero : point ≠ 0)
    (hsolution : NonlinearEigenvalue.IsSolution operator parameter point) :
    ¬ ∃ contraction : ℝ, contraction < 1 ∧
      ∀ first second,
        ‖operator parameter first - operator parameter second‖ ≤
          contraction * ‖first - second‖ := by
  rintro ⟨contraction, hcontraction, hcontractive⟩
  have htrivial : NonlinearEigenvalue.IsSolution
      operator parameter (0 : Space) := by
    exact (hzero).symm
  have heq := contractive_parameter_has_unique_solution
    operator parameter contraction hcontraction hcontractive
    point 0 hsolution htrivial
  exact hnonzero heq

end PaperProgress

namespace PaperProgress

theorem zero_residual_identifies_contractive_solution
    {Parameter Space : Type*} [NormedAddCommGroup Space]
    (operator : Parameter → Space → Space) (parameter : Parameter)
    (contraction : ℝ) (hcontraction : contraction < 1)
    (hcontractive : ∀ first second,
      ‖operator parameter first - operator parameter second‖ ≤
        contraction * ‖first - second‖)
    (solution approximation : Space)
    (hsolution : NonlinearEigenvalue.IsSolution operator parameter solution)
    (hzero : PaperExtension.node_n0002_fixedPointResidual
      operator parameter approximation = 0) :
    approximation = solution := by
  have hbound := contractive_solution_error_le_residual
    operator parameter contraction hcontraction hcontractive
    solution approximation hsolution
  rw [hzero, norm_zero, zero_div] at hbound
  have hnorm : ‖approximation - solution‖ = 0 :=
    le_antisymm hbound (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end PaperProgress

namespace PaperProgress

theorem contractive_solutions_stable_under_parameter_change
    {Parameter Space : Type*} [NormedAddCommGroup Space]
    (operator : Parameter → Space → Space)
    (firstParameter secondParameter : Parameter)
    (contraction : ℝ) (hcontraction : contraction < 1)
    (hcontractive : ∀ first second,
      ‖operator firstParameter first - operator firstParameter second‖ ≤
        contraction * ‖first - second‖)
    (firstSolution secondSolution : Space)
    (hfirst : NonlinearEigenvalue.IsSolution
      operator firstParameter firstSolution)
    (hsecond : NonlinearEigenvalue.IsSolution
      operator secondParameter secondSolution)
    (parameterError : ℝ)
    (hparameter : ‖operator firstParameter secondSolution -
      operator secondParameter secondSolution‖ ≤ parameterError) :
    ‖secondSolution - firstSolution‖ ≤
      parameterError / (1 - contraction) := by
  have hbound := contractive_solution_error_le_residual
    operator firstParameter contraction hcontraction hcontractive
    firstSolution secondSolution hfirst
  have hresidual :
      ‖PaperExtension.node_n0002_fixedPointResidual
        operator firstParameter secondSolution‖ ≤ parameterError := by
    unfold PaperExtension.node_n0002_fixedPointResidual
    have hsecond' : operator secondParameter secondSolution =
        secondSolution := hsecond.symm
    calc
      ‖secondSolution - operator firstParameter secondSolution‖ =
          ‖operator firstParameter secondSolution - secondSolution‖ :=
            norm_sub_rev _ _
      _ = ‖operator firstParameter secondSolution -
          operator secondParameter secondSolution‖ := by rw [hsecond']
      _ ≤ parameterError := hparameter
  calc
    ‖secondSolution - firstSolution‖ ≤
        ‖PaperExtension.node_n0002_fixedPointResidual
          operator firstParameter secondSolution‖ / (1 - contraction) := hbound
    _ ≤ parameterError / (1 - contraction) := by
      exact div_le_div_of_nonneg_right hresidual (by linarith)

end PaperProgress
