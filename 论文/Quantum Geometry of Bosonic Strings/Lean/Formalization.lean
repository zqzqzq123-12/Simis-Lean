import Mathlib

namespace Source_016

noncomputable def hf_n0028 (X : Type) (eigval : ℕ → ℝ) (ψ : ℕ → X → ℝ) (ε : ℝ) : X → X → ℝ :=
  fun x y => ∑' n : ℕ, (ψ n x * ψ n y / eigval n) * Real.exp (-ε * eigval n)

end Source_016

namespace PaperExtension

noncomputable def node_n0004_worldsheetDensity
    (dimension : ℕ) (sqrtDet : ℝ)
    (inverseMetric : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ) : ℝ :=
  sqrtDet * ∑ a : Fin 2, ∑ b : Fin 2, ∑ coordinate : Fin dimension,
    inverseMetric a b *
      embeddingDerivative a coordinate *
      embeddingDerivative b coordinate

end PaperExtension

namespace PaperProgress

theorem worldsheetDensity_scale
    (dimension : ℕ) (scale sqrtDet : ℝ)
    (inverseMetric : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ) :
    PaperExtension.node_n0004_worldsheetDensity dimension
      (scale * sqrtDet) inverseMetric embeddingDerivative =
    scale * PaperExtension.node_n0004_worldsheetDensity
      dimension sqrtDet inverseMetric embeddingDerivative := by
  unfold PaperExtension.node_n0004_worldsheetDensity
  ring

end PaperProgress

namespace PaperProgress

theorem worldsheetDensity_embedding_scale
    (dimension : ℕ) (scale sqrtDet : ℝ)
    (inverseMetric : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ) :
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      inverseMetric (fun a i => scale * embeddingDerivative a i) =
    scale ^ 2 * PaperExtension.node_n0004_worldsheetDensity dimension
      sqrtDet inverseMetric embeddingDerivative := by
  unfold PaperExtension.node_n0004_worldsheetDensity
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro i hi
  ring

end PaperProgress

namespace PaperProgress

theorem worldsheetDensity_skewMetric_zero
    (dimension : ℕ) (sqrtDet : ℝ)
    (inverseMetric : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ)
    (hskew : ∀ a b, inverseMetric a b = -inverseMetric b a) :
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      inverseMetric embeddingDerivative = 0 := by
  have h00 : inverseMetric 0 0 = 0 := by
    have h := hskew 0 0
    linarith
  have h11 : inverseMetric 1 1 = 0 := by
    have h := hskew 1 1
    linarith
  have h10 : inverseMetric 1 0 = -inverseMetric 0 1 := hskew 1 0
  have hswap :
      (∑ x : Fin dimension, inverseMetric 0 1 *
        embeddingDerivative 0 x * embeddingDerivative 1 x) =
      (∑ x : Fin dimension, inverseMetric 0 1 *
        embeddingDerivative 1 x * embeddingDerivative 0 x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  unfold PaperExtension.node_n0004_worldsheetDensity
  simp only [Fin.sum_univ_two]
  simp [h00, h11, h10, Finset.sum_add_distrib, mul_add, add_mul]
  rw [hswap]
  ring

end PaperProgress

namespace PaperProgress

theorem worldsheetDensity_embedding_sign_invariant
    (dimension : ℕ) (sqrtDet : ℝ)
    (inverseMetric : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ) :
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      inverseMetric (fun a i => -embeddingDerivative a i) =
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      inverseMetric embeddingDerivative := by
  simpa using worldsheetDensity_embedding_scale dimension (-1)
    sqrtDet inverseMetric embeddingDerivative

end PaperProgress

namespace PaperProgress

theorem worldsheetDensity_metric_add
    (dimension : ℕ) (sqrtDet : ℝ)
    (first second : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ) :
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      (fun a b => first a b + second a b) embeddingDerivative =
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      first embeddingDerivative +
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      second embeddingDerivative := by
  unfold PaperExtension.node_n0004_worldsheetDensity
  simp only [add_mul, Finset.sum_add_distrib]
  ring

noncomputable def symmetricMetricPart
    (metric : Fin 2 → Fin 2 → ℝ) (first second : Fin 2) : ℝ :=
  (metric first second + metric second first) / 2

noncomputable def skewMetricPart
    (metric : Fin 2 → Fin 2 → ℝ) (first second : Fin 2) : ℝ :=
  (metric first second - metric second first) / 2

theorem worldsheetDensity_depends_only_on_symmetric_metric
    (dimension : ℕ) (sqrtDet : ℝ)
    (metric : Fin 2 → Fin 2 → ℝ)
    (embeddingDerivative : Fin 2 → Fin dimension → ℝ) :
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      metric embeddingDerivative =
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
      (symmetricMetricPart metric) embeddingDerivative := by
  have hdecomposition : metric =
      fun a b => symmetricMetricPart metric a b +
        skewMetricPart metric a b := by
    funext a b
    unfold symmetricMetricPart skewMetricPart
    ring
  have hskew : ∀ a b,
      skewMetricPart metric a b = -skewMetricPart metric b a := by
    intro a b
    unfold skewMetricPart
    ring
  calc
    PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
        metric embeddingDerivative =
      PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
        (fun a b => symmetricMetricPart metric a b +
          skewMetricPart metric a b) embeddingDerivative := by
            exact congrArg
              (fun g => PaperExtension.node_n0004_worldsheetDensity
                dimension sqrtDet g embeddingDerivative) hdecomposition
    _ = PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
        (symmetricMetricPart metric) embeddingDerivative +
      PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
        (skewMetricPart metric) embeddingDerivative :=
          worldsheetDensity_metric_add dimension sqrtDet
            (symmetricMetricPart metric) (skewMetricPart metric)
            embeddingDerivative
    _ = PaperExtension.node_n0004_worldsheetDensity dimension sqrtDet
        (symmetricMetricPart metric) embeddingDerivative := by
          rw [worldsheetDensity_skewMetric_zero dimension sqrtDet
            (skewMetricPart metric) embeddingDerivative hskew]
          ring

end PaperProgress
