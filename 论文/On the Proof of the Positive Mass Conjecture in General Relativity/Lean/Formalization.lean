import Mathlib

namespace PaperExtension

def node_n0010_asymptoticMetricExpansion
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound : ℝ) : Prop :=
  ∀ x, 0 < radius x → ∀ i j,
    metric x i j =
      (1 + massParameter / radius x) *
        (if i = j then (1 : ℝ) else 0) + correction x i j ∧
    |correction x i j| ≤ decayBound / (1 + (radius x) ^ 2)

end PaperExtension

namespace PaperProgress

theorem asymptoticMetric_deviation_bound
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound : ℝ)
    (hmetric : PaperExtension.node_n0010_asymptoticMetricExpansion
      metric correction radius massParameter decayBound)
    (x : Fin 3 → ℝ) (hx : 0 < radius x) (i j : Fin 3) :
    |metric x i j -
      (1 + massParameter / radius x) *
        (if i = j then (1 : ℝ) else 0)| ≤
      decayBound / (1 + (radius x) ^ 2) := by
  rcases hmetric x hx i j with ⟨heq, hbound⟩
  rw [heq]
  simpa using hbound

end PaperProgress

namespace PaperProgress

theorem asymptoticMetric_offDiagonal_bound
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound : ℝ)
    (hmetric : PaperExtension.node_n0010_asymptoticMetricExpansion
      metric correction radius massParameter decayBound)
    (x : Fin 3 → ℝ) (hx : 0 < radius x)
    (i j : Fin 3) (hij : i ≠ j) :
    |metric x i j| ≤ decayBound / (1 + (radius x) ^ 2) := by
  rcases hmetric x hx i j with ⟨heq, hbound⟩
  rw [heq, if_neg hij]
  simpa using hbound

end PaperProgress

namespace PaperProgress

theorem asymptoticMetric_diagonal_flatness_bound
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound : ℝ)
    (hmetric : PaperExtension.node_n0010_asymptoticMetricExpansion
      metric correction radius massParameter decayBound)
    (x : Fin 3 → ℝ) (hx : 0 < radius x) (i : Fin 3) :
    |metric x i i - 1| ≤
      |massParameter| / radius x +
        decayBound / (1 + (radius x) ^ 2) := by
  rcases hmetric x hx i i with ⟨heq, hbound⟩
  simp at heq
  calc
    |metric x i i - 1| =
        |massParameter / radius x + correction x i i| := by
          rw [heq]
          congr 1
          ring
    _ ≤ |massParameter / radius x| + |correction x i i| :=
      abs_add_le _ _
    _ ≤ |massParameter| / radius x +
          decayBound / (1 + (radius x) ^ 2) := by
      rw [abs_div, abs_of_pos hx]
      exact add_le_add (le_refl _) hbound

end PaperProgress

namespace PaperProgress

theorem asymptoticMetric_trace_deviation_bound
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound : ℝ)
    (hmetric : PaperExtension.node_n0010_asymptoticMetricExpansion
      metric correction radius massParameter decayBound)
    (x : Fin 3 → ℝ) (hx : 0 < radius x) :
    |(∑ i : Fin 3, metric x i i) -
      3 * (1 + massParameter / radius x)| ≤
      3 * (decayBound / (1 + (radius x) ^ 2)) := by
  have h0 := hmetric x hx 0 0
  have h1 := hmetric x hx 1 1
  have h2 := hmetric x hx 2 2
  simp only [if_true, mul_one] at h0 h1 h2
  have htrace :
      (∑ i : Fin 3, metric x i i) -
        3 * (1 + massParameter / radius x) =
        correction x 0 0 + correction x 1 1 + correction x 2 2 := by
    simp only [Fin.sum_univ_three, h0.1, h1.1, h2.1]
    ring
  rw [htrace]
  have htriangle :
      |correction x 0 0 + correction x 1 1 + correction x 2 2| ≤
        |correction x 0 0| + |correction x 1 1| +
          |correction x 2 2| := by
    calc
      _ ≤ |correction x 0 0 + correction x 1 1| +
          |correction x 2 2| := abs_add_le _ _
      _ ≤ |correction x 0 0| + |correction x 1 1| +
          |correction x 2 2| := by
            linarith [abs_add_le (correction x 0 0)
              (correction x 1 1)]
  linarith [h0.2, h1.2, h2.2]

end PaperProgress


namespace PaperProgress

theorem asymptoticMetric_offDiagonal_uniform_bound
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound threshold : ℝ)
    (hmetric : PaperExtension.node_n0010_asymptoticMetricExpansion
      metric correction radius massParameter decayBound)
    (hdecay : 0 ≤ decayBound) (hthreshold : 0 < threshold)
    (x : Fin 3 → ℝ) (hradius : threshold ≤ radius x)
    (i j : Fin 3) (hij : i ≠ j) :
    |metric x i j| ≤ decayBound / (1 + threshold ^ 2) := by
  have hx : 0 < radius x := lt_of_lt_of_le hthreshold hradius
  calc
    |metric x i j| ≤ decayBound / (1 + (radius x) ^ 2) :=
      asymptoticMetric_offDiagonal_bound metric correction radius
        massParameter decayBound hmetric x hx i j hij
    _ ≤ decayBound / (1 + threshold ^ 2) := by
      apply div_le_div_of_nonneg_left hdecay (by positivity)
      nlinarith [sq_nonneg (radius x - threshold)]

theorem asymptoticMetric_diagonal_uniform_bound
    (metric correction : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (radius : (Fin 3 → ℝ) → ℝ)
    (massParameter decayBound threshold : ℝ)
    (hmetric : PaperExtension.node_n0010_asymptoticMetricExpansion
      metric correction radius massParameter decayBound)
    (hdecay : 0 ≤ decayBound) (hthreshold : 0 < threshold)
    (x : Fin 3 → ℝ) (hradius : threshold ≤ radius x)
    (i : Fin 3) :
    |metric x i i - 1| ≤
      |massParameter| / threshold + decayBound / (1 + threshold ^ 2) := by
  have hx : 0 < radius x := lt_of_lt_of_le hthreshold hradius
  calc
    |metric x i i - 1| ≤
        |massParameter| / radius x +
          decayBound / (1 + (radius x) ^ 2) :=
      asymptoticMetric_diagonal_flatness_bound metric correction radius
        massParameter decayBound hmetric x hx i
    _ ≤ |massParameter| / threshold +
          decayBound / (1 + threshold ^ 2) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (abs_nonneg _)
          hthreshold hradius
      · apply div_le_div_of_nonneg_left hdecay (by positivity)
        nlinarith [sq_nonneg (radius x - threshold)]

end PaperProgress
