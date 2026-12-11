import Mathlib

namespace FunctionalLinearRegression

variable {Predictor Response : Type*}
variable [AddCommGroup Predictor] [AddCommGroup Response]

def meanResponse (intercept : Response)
    (regression : Predictor →+ Response) (meanPredictor : Predictor) : Response :=
  intercept + regression meanPredictor

theorem centered_response
    (intercept : Response)
    (regression : Predictor →+ Response)
    (predictor meanPredictor : Predictor) :
    (intercept + regression predictor) -
        meanResponse intercept regression meanPredictor =
      regression (predictor - meanPredictor) := by
  simp only [meanResponse, map_sub]
  abel

end FunctionalLinearRegression

namespace PaperExtension

noncomputable def node_n0008_spectralRegressionEstimate
    (predictorModes responseModes : ℕ)
    (crossCovariance : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t : ℝ) : ℝ :=
  ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
    crossCovariance k m / responseEigenvalue m *
      responseBasis m s * predictorBasis k t

end PaperExtension

namespace PaperProgress

theorem spectralRegressionEstimate_add_crossCovariance
    (predictorModes responseModes : ℕ)
    (first second : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t : ℝ) :
    PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes (fun k m => first k m + second k m)
      responseEigenvalue responseBasis predictorBasis s t =
    PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes first
      responseEigenvalue responseBasis predictorBasis s t +
    PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes second
      responseEigenvalue responseBasis predictorBasis s t := by
  simp [PaperExtension.node_n0008_spectralRegressionEstimate,
    add_div, add_mul, Finset.sum_add_distrib]

end PaperProgress

namespace PaperProgress

theorem spectralRegressionEstimate_abs_bound
    (predictorModes responseModes : ℕ)
    (crossCovariance : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t lowerEigenvalue : ℝ)
    (hlower : 0 < lowerEigenvalue)
    (heigen : ∀ m, lowerEigenvalue ≤ responseEigenvalue m) :
    |PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes crossCovariance responseEigenvalue
      responseBasis predictorBasis s t| ≤
    ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
      |crossCovariance k m| / lowerEigenvalue *
        |responseBasis m s| * |predictorBasis k t| := by
  have hterm (k : Fin predictorModes) (m : Fin responseModes) :
      |crossCovariance k m / responseEigenvalue m *
        responseBasis m s * predictorBasis k t| ≤
      |crossCovariance k m| / lowerEigenvalue *
        |responseBasis m s| * |predictorBasis k t| := by
    have hpositive : 0 < responseEigenvalue m :=
      lt_of_lt_of_le hlower (heigen m)
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hpositive]
    have hdiv : |crossCovariance k m| / responseEigenvalue m ≤
        |crossCovariance k m| / lowerEigenvalue :=
      div_le_div_of_nonneg_left (abs_nonneg _) hlower (heigen m)
    gcongr
  unfold PaperExtension.node_n0008_spectralRegressionEstimate
  calc
    |∑ k : Fin predictorModes, ∑ m : Fin responseModes,
      crossCovariance k m / responseEigenvalue m *
        responseBasis m s * predictorBasis k t| ≤
      ∑ k : Fin predictorModes, |∑ m : Fin responseModes,
        crossCovariance k m / responseEigenvalue m *
          responseBasis m s * predictorBasis k t| := by
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
        |crossCovariance k m / responseEigenvalue m *
          responseBasis m s * predictorBasis k t| := by
        apply Finset.sum_le_sum
        intro k hk
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
        |crossCovariance k m| / lowerEigenvalue *
          |responseBasis m s| * |predictorBasis k t| := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro m hm
        exact hterm k m

end PaperProgress

namespace PaperProgress

theorem spectralRegressionEstimate_difference_bound
    (predictorModes responseModes : ℕ)
    (first second : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t lowerEigenvalue : ℝ)
    (hlower : 0 < lowerEigenvalue)
    (heigen : ∀ m, lowerEigenvalue ≤ responseEigenvalue m) :
    |PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes first
      responseEigenvalue responseBasis predictorBasis s t -
      PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes second
      responseEigenvalue responseBasis predictorBasis s t| ≤
    ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
      |first k m - second k m| / lowerEigenvalue *
        |responseBasis m s| * |predictorBasis k t| := by
  have hsum := spectralRegressionEstimate_add_crossCovariance
    predictorModes responseModes
    (fun k m => first k m - second k m) second
    responseEigenvalue responseBasis predictorBasis s t
  simp only [sub_add_cancel] at hsum
  have hdiff :
      PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes first
        responseEigenvalue responseBasis predictorBasis s t -
      PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes second
        responseEigenvalue responseBasis predictorBasis s t =
      PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes (fun k m => first k m - second k m)
        responseEigenvalue responseBasis predictorBasis s t := by
    rw [hsum]
    ring
  rw [hdiff]
  exact spectralRegressionEstimate_abs_bound
    predictorModes responseModes
    (fun k m => first k m - second k m)
    responseEigenvalue responseBasis predictorBasis s t
    lowerEigenvalue hlower heigen

end PaperProgress

namespace PaperProgress

theorem finiteModeRegressionEstimate_tendsto
    (predictorModes responseModes : ℕ)
    (crossCovariance : ℕ → Fin predictorModes → Fin responseModes → ℝ)
    (limitCovariance : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t : ℝ)
    (hconverges : ∀ k m,
      Filter.Tendsto (fun n => crossCovariance n k m)
        Filter.atTop (nhds (limitCovariance k m))) :
    Filter.Tendsto
      (fun n => PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes (crossCovariance n)
        responseEigenvalue responseBasis predictorBasis s t)
      Filter.atTop
      (nhds (PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes limitCovariance
        responseEigenvalue responseBasis predictorBasis s t)) := by
  unfold PaperExtension.node_n0008_spectralRegressionEstimate
  apply tendsto_finsetSum Finset.univ
  intro k hk
  apply tendsto_finsetSum Finset.univ
  intro m hm
  exact (((hconverges k m).div_const (responseEigenvalue m)).mul_const
    (responseBasis m s)).mul_const (predictorBasis k t)

end PaperProgress

namespace PaperProgress

theorem finiteModeRegressionEstimate_joint_tendsto
    (predictorModes responseModes : ℕ)
    (crossCovariance : ℕ → Fin predictorModes → Fin responseModes → ℝ)
    (limitCovariance : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : ℕ → Fin responseModes → ℝ)
    (limitEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t : ℝ)
    (hcovariance : ∀ k m,
      Filter.Tendsto (fun n => crossCovariance n k m)
        Filter.atTop (nhds (limitCovariance k m)))
    (heigenvalue : ∀ m,
      Filter.Tendsto (fun n => responseEigenvalue n m)
        Filter.atTop (nhds (limitEigenvalue m)))
    (hnonzero : ∀ m, limitEigenvalue m ≠ 0) :
    Filter.Tendsto
      (fun n => PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes (crossCovariance n)
        (responseEigenvalue n) responseBasis predictorBasis s t)
      Filter.atTop
      (nhds (PaperExtension.node_n0008_spectralRegressionEstimate
        predictorModes responseModes limitCovariance
        limitEigenvalue responseBasis predictorBasis s t)) := by
  unfold PaperExtension.node_n0008_spectralRegressionEstimate
  apply tendsto_finsetSum Finset.univ
  intro k hk
  apply tendsto_finsetSum Finset.univ
  intro m hm
  exact ((((hcovariance k m).div (heigenvalue m)
    (hnonzero m)).mul_const (responseBasis m s)).mul_const
      (predictorBasis k t))

end PaperProgress

namespace PaperProgress

theorem spectralRegressionEstimate_uniform_perturbation_bound
    (predictorModes responseModes : ℕ)
    (first second : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t lowerEigenvalue error : ℝ)
    (hlower : 0 < lowerEigenvalue)
    (heigen : ∀ m, lowerEigenvalue ≤ responseEigenvalue m)
    (herror : ∀ k m, |first k m - second k m| ≤ error) :
    |PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes first
      responseEigenvalue responseBasis predictorBasis s t -
      PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes second
      responseEigenvalue responseBasis predictorBasis s t| ≤
    ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
      error / lowerEigenvalue * |responseBasis m s| *
        |predictorBasis k t| := by
  calc
    _ ≤ ∑ k : Fin predictorModes, ∑ m : Fin responseModes,
        |first k m - second k m| / lowerEigenvalue *
          |responseBasis m s| * |predictorBasis k t| :=
      spectralRegressionEstimate_difference_bound
        predictorModes responseModes first second responseEigenvalue
        responseBasis predictorBasis s t lowerEigenvalue hlower heigen
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro m hm
      gcongr
      exact herror k m

end PaperProgress


namespace PaperProgress

theorem spectralRegressionEstimate_scale_crossCovariance
    (predictorModes responseModes : ℕ)
    (scale : ℝ)
    (crossCovariance : Fin predictorModes → Fin responseModes → ℝ)
    (responseEigenvalue : Fin responseModes → ℝ)
    (responseBasis : Fin responseModes → ℝ → ℝ)
    (predictorBasis : Fin predictorModes → ℝ → ℝ)
    (s t : ℝ) :
    PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes (fun k m => scale * crossCovariance k m)
      responseEigenvalue responseBasis predictorBasis s t =
    scale * PaperExtension.node_n0008_spectralRegressionEstimate
      predictorModes responseModes crossCovariance
      responseEigenvalue responseBasis predictorBasis s t := by
  simp [PaperExtension.node_n0008_spectralRegressionEstimate,
    Finset.mul_sum, mul_div_assoc, mul_left_comm, mul_assoc]

end PaperProgress
