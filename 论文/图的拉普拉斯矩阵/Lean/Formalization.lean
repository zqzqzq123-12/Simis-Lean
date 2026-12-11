import Mathlib

namespace Source_015

def hf_n0079 {V : Type*} (G : SimpleGraph V) (X Y C : Set V) : Prop :=
  (Disjoint X Y ∧ Disjoint X C ∧ Disjoint Y C ∧ X ∪ Y ∪ C = Set.univ) ∧ ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → ¬ G.Adj x y

end Source_015

namespace Source_016

def hf_n0080 (n : ℕ) (spectrum : Fin (n + 2) → ℝ) : ℝ :=
  spectrum ⟨1, by omega⟩

end Source_016

namespace Source_019

def hf_n0061 {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommSemiring R] (A : Matrix n n R) : R := (
  Matrix.permanent A
)

end Source_019

namespace Source_020

def hf_n0063 {V : Type} (n : ℕ) (laplacianCharPoly : V → Polynomial ℤ) (G : V) (t : ℕ) : ℤ := (
  (laplacianCharPoly G).coeff (n - t)
)

end Source_020

namespace Source_021

def hf_n0069 (n m : ℕ) (Q : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ := (
  Q * Matrix.transpose Q
)

end Source_021

namespace Source_022

noncomputable def hf_n0075 (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) : Polynomial ℝ := (
  Matrix.permanent (R := Polynomial ℝ) (n := Fin n) ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) - L.map (Polynomial.C : ℝ → Polynomial ℝ))
)

end Source_022

namespace PaperExtension

def node_n0069_incidenceEntry
    {Vertex Edge : Type*} [DecidableEq Vertex]
    (positive negative : Edge → Vertex)
    (vertex : Vertex) (edge : Edge) : ℤ :=
  if vertex = positive edge then 1
  else if vertex = negative edge then -1 else 0

theorem node_n0069_incidenceEntry_positive
    {Vertex Edge : Type*} [DecidableEq Vertex]
    (positive negative : Edge → Vertex) (edge : Edge) :
    node_n0069_incidenceEntry positive negative (positive edge) edge = 1 := by
  simp [node_n0069_incidenceEntry]

end PaperExtension

namespace PaperProgress

theorem incidenceLaplacian_symmetric
    (n m : ℕ) (incidence : Matrix (Fin n) (Fin m) ℝ) :
    (Source_021.hf_n0069 n m incidence).transpose =
      Source_021.hf_n0069 n m incidence := by
  simp [Source_021.hf_n0069, Matrix.transpose_mul]

end PaperProgress

namespace PaperProgress

theorem incidenceLaplacian_diagonal_nonnegative
    (n m : ℕ) (incidence : Matrix (Fin n) (Fin m) ℝ)
    (vertex : Fin n) :
    0 ≤ Source_021.hf_n0069 n m incidence vertex vertex := by
  unfold Source_021.hf_n0069
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg (fun edge _ => mul_self_nonneg (incidence vertex edge))

end PaperProgress

namespace PaperProgress

theorem incidenceLaplacian_posSemidef
    (n m : ℕ) (incidence : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.PosSemidef (Source_021.hf_n0069 n m incidence) := by
  simpa only [Source_021.hf_n0069, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose incidence)

end PaperProgress

namespace PaperProgress

theorem incidenceLaplacian_quadratic_nonnegative
    (n m : ℕ) (incidence : Matrix (Fin n) (Fin m) ℝ)
    (coordinates : Fin n → ℝ) :
    0 ≤ dotProduct coordinates
      ((Source_021.hf_n0069 n m incidence).mulVec coordinates) := by
  exact (incidenceLaplacian_posSemidef n m incidence).dotProduct_mulVec_nonneg coordinates

end PaperProgress

namespace PaperProgress

theorem incidenceLaplacian_trace_nonnegative
    (n m : ℕ) (incidence : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ Matrix.trace (Source_021.hf_n0069 n m incidence) := by
  apply Finset.sum_nonneg
  intro vertex hvertex
  exact incidenceLaplacian_diagonal_nonnegative n m incidence vertex

end PaperProgress

namespace PaperProgress

theorem graph_complement_laplacian_sum
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    graph.lapMatrix ℝ + graphᶜ.lapMatrix ℝ =
      (⊤ : SimpleGraph Vertex).lapMatrix ℝ := by
  have hdegree (vertex : Vertex) :
      graph.degree vertex + graphᶜ.degree vertex =
        Fintype.card Vertex - 1 := by
    rw [SimpleGraph.degree_compl]
    have hlt := graph.degree_lt_card_verts vertex
    omega
  have hdiag : graph.degMatrix ℝ + graphᶜ.degMatrix ℝ =
      (⊤ : SimpleGraph Vertex).degMatrix ℝ := by
    ext i j
    by_cases h : i = j
    · subst j
      have hc : (graph.degree i : ℝ) + (graphᶜ.degree i : ℝ) =
          ((Fintype.card Vertex - 1 : ℕ) : ℝ) := by
        exact_mod_cast hdegree i
      simpa [SimpleGraph.degMatrix, SimpleGraph.complete_graph_degree] using hc
    · simp [SimpleGraph.degMatrix, h]
  have hadj : graph.adjMatrix ℝ + graphᶜ.adjMatrix ℝ =
      (⊤ : SimpleGraph Vertex).adjMatrix ℝ := by
    simpa only [SimpleGraph.completeGraph_eq_top] using
      (SimpleGraph.IsCompl.adjMatrix_add_adjMatrix_eq_adjMatrix_completeGraph ℝ
        (isCompl_compl : IsCompl graph graphᶜ))
  unfold SimpleGraph.lapMatrix
  rw [← hdiag, ← hadj]
  abel

theorem graph_complement_laplacian_formula
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    graph.lapMatrix ℝ + graphᶜ.lapMatrix ℝ =
      (Fintype.card Vertex : Matrix Vertex Vertex ℝ) - Matrix.of (1 : Vertex → Vertex → ℝ) := by
  rw [graph_complement_laplacian_sum graph,
    SimpleGraph.lapMatrix_top]

end PaperProgress

namespace PaperProgress

theorem graph_laplacian_trace_eq_twice_edges
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    Matrix.trace (graph.lapMatrix ℝ) =
      2 * (graph.edgeFinset.card : ℝ) := by
  have hdiag (vertex : Vertex) :
      graph.lapMatrix ℝ vertex vertex = (graph.degree vertex : ℝ) := by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply]
  calc
    Matrix.trace (graph.lapMatrix ℝ) =
        ∑ vertex : Vertex, (graph.degree vertex : ℝ) := by
          simp [Matrix.trace, hdiag]
    _ = ((∑ vertex : Vertex, graph.degree vertex : ℕ) : ℝ) := by norm_cast
    _ = 2 * (graph.edgeFinset.card : ℝ) := by
      rw [graph.sum_degrees_eq_twice_card_edges]
      norm_cast

end PaperProgress

namespace PaperProgress

theorem graph_laplacian_zero_iff_constant_of_preconnected
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (hconnected : graph.Preconnected) (coordinates : Vertex → ℝ) :
    (graph.lapMatrix ℝ).mulVec coordinates = 0 ↔
      ∀ first second : Vertex, coordinates first = coordinates second := by
  rw [graph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  constructor
  · intro h first second
    exact h first second (hconnected first second)
  · intro h first second _
    exact h first second

theorem graph_laplacian_nullity_eq_components
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    Module.finrank ℝ (graph.lapMatrix ℝ).toLin'.ker =
      Fintype.card graph.ConnectedComponent := by
  exact (graph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix).symm

end PaperProgress

namespace PaperProgress

theorem graph_laplacian_energy_mono
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (small large : SimpleGraph Vertex)
    [DecidableRel small.Adj] [DecidableRel large.Adj]
    (hsub : small ≤ large) (coordinates : Vertex → ℝ) :
    Matrix.toLinearMap₂' ℝ (small.lapMatrix ℝ) coordinates coordinates ≤
      Matrix.toLinearMap₂' ℝ (large.lapMatrix ℝ) coordinates coordinates := by
  classical
  rw [SimpleGraph.lapMatrix_toLinearMap₂',
    SimpleGraph.lapMatrix_toLinearMap₂']
  apply div_le_div_of_nonneg_right ?_ (by norm_num)
  apply Finset.sum_le_sum
  intro first hfirst
  apply Finset.sum_le_sum
  intro second hsecond
  by_cases hadj : small.Adj first second
  · have hlarge : large.Adj first second := hsub hadj
    simp [hadj, hlarge]
  · by_cases hlarge : large.Adj first second
    · simpa [hadj, hlarge] using
        (sq_nonneg (coordinates first - coordinates second))
    · simp [hadj, hlarge]

end PaperProgress

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Lap

variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev lap (R : Type*) [AddGroupWithOne R] : Matrix V V R := G.lapMatrix R

def adjEntry (i j : V) : ℝ := if G.Adj i j then 1 else 0

@[simp]
theorem lap_apply (a b : V) :
    lap G ℝ a b = (if a = b then (G.degree a : ℝ) else if G.Adj a b then -1 else 0) := by
  by_cases h : a = b
  · subst h
    simp [lap, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  · rw [lap, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix, Matrix.of_apply, if_neg h]
    split_ifs <;> ring

@[simp]
theorem lap_diag (a : V) : lap G ℝ a a = (G.degree a : ℝ) := by
  simp [lap_apply]

theorem lap_offdiag {a b : V} (hab : a ≠ b) :
    lap G ℝ a b = if G.Adj a b then (-1 : ℝ) else 0 := by
  rw [lap_apply]; simp [hab]

theorem lap_isHermitian : (lap G ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ

theorem lap_isSymm : (lap G ℝ).IsSymm := G.isSymm_lapMatrix ℝ

theorem lap_posSemidef : (lap G ℝ).PosSemidef := G.posSemidef_lapMatrix ℝ

theorem lap_mulVec_one : lap G ℝ *ᵥ (1 : V → ℝ) = 0 :=
  G.lapMatrix_mulVec_one_eq_zero ℝ

theorem lap_row_sum (a : V) : ∑ b, lap G ℝ a b = 0 := by
  have h := congrFun (lap_mulVec_one G) a
  simpa [Matrix.mulVec, dotProduct, Pi.one_apply] using h

theorem lap_offdiag_nonpos {a b : V} (hab : a ≠ b) : lap G ℝ a b ≤ 0 := by
  rw [lap_offdiag G hab]; split_ifs <;> norm_num

theorem lap_det_eq_zero [Nonempty V] : (lap G ℝ).det = 0 :=
  G.det_lapMatrix_eq_zero ℝ

theorem lap_zero_mem_spectrum [Nonempty V] : (0 : ℝ) ∈ spectrum ℝ (lap G ℝ) :=
  G.zero_mem_spectrum_lapMatrix ℝ

end Lap

section QuadraticForm

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem adjEntry_row_sum (i : V) : ∑ j, adjEntry G i j = (G.degree i : ℝ) := by
  rw [SimpleGraph.degree_eq_sum_if_adj]
  rfl

theorem sum_quadratic_identity (A : V → V → ℝ) (d : V → ℝ)
    (hd : ∀ i, d i = ∑ j, A i j) (hsymm : ∀ i j, A i j = A j i) (f g : V → ℝ) :
    ∑ i, ∑ j, A i j * (f i - f j) * (g i - g j) =
      2 * (∑ i, d i * f i * g i - ∑ i, ∑ j, A i j * f i * g j) := by
  have expand : ∀ i j : V, A i j * (f i - f j) * (g i - g j) =
      A i j * (f i * g i) - A i j * (f i * g j) - A i j * (f j * g i)
        + A i j * (f j * g j) := by
    intro i j; ring
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, A i j * (f i * g i) = ∑ i, d i * f i * g i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← hd i]
    ring
  have h4 : ∑ i, ∑ j, A i j * (f j * g j) = ∑ i, d i * f i * g i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    rw [show (∑ i, A i j) = d j by
      rw [show (∑ i, A i j) = ∑ i, A j i from
        Finset.sum_congr rfl (fun i _ => hsymm i j)]
      rw [← hd j]]
    ring
  have h2 : ∑ i, ∑ j, A i j * (f i * g j) = ∑ i, ∑ j, A i j * f i * g j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _; ring
  have h3 : ∑ i, ∑ j, A i j * (f j * g i) = ∑ i, ∑ j, A i j * f i * g j := by
    rw [show (∑ i, ∑ j, A i j * (f j * g i))
        = ∑ j, ∑ i, A i j * (f j * g i) from Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    calc ∑ i, A i x * (f x * g i)
        = ∑ j, A j x * (f x * g j) := rfl
      _ = ∑ j, A x j * (f x * g j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hsymm j x]
      _ = ∑ j, A x j * f x * g j := by
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [h1, h4, h2, h3]; ring

theorem lap_quadratic_form (x : V → ℝ) :
    x ⬝ᵥ (lap G ℝ *ᵥ x) =
      (1 / 2) * ∑ p : V × V, adjEntry G p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
  have h := G.lapMatrix_toLinearMap₂' ℝ x
  rw [← Matrix.toLinearMap₂'_apply']
  change ((toLinearMap₂' ℝ) (G.lapMatrix ℝ)) x x = _
  rw [h, Fintype.sum_prod_type]
  have hsum : ∑ i, ∑ j, (if G.Adj i j then (x i - x j) ^ 2 else 0) =
      ∑ i, ∑ j, adjEntry G i j * (x i - x j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [adjEntry]
    split_ifs <;> ring
  rw [hsum]
  ring

theorem lap_quadratic_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ (lap G ℝ *ᵥ x) := by
  rw [lap_quadratic_form G x]
  have h : 0 ≤ ∑ p : V × V, adjEntry G p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
    apply Finset.sum_nonneg
    intro p _
    have h1 : 0 ≤ adjEntry G p.1 p.2 := by
      simp only [adjEntry]; split_ifs <;> norm_num
    positivity
  linarith

end QuadraticForm

section Incidence

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def single (a : V) : V → ℝ := fun i => if a = i then 1 else 0

@[simp]
theorem single_apply (a i : V) : single a i = if a = i then 1 else 0 := rfl

def inc : Matrix V (V × V) ℝ :=
  fun a p => adjEntry G p.1 p.2 * (single a p.1 - single a p.2)

theorem single_mul_sum (i : V) (x : V → ℝ) : ∑ a, single a i * x a = x i := by
  rw [show (∑ a, single a i * x a) = ∑ a, (if a = i then x a else 0) from
    Finset.sum_congr rfl (fun a _ => by
      rw [single_apply]
      by_cases h : a = i <;> simp [h])]
  rw [Finset.sum_ite_eq']
  simp

theorem quadratic_single (M : Matrix V V ℝ) (i : V) :
    (Pi.single i 1) ⬝ᵥ (M *ᵥ (Pi.single i 1)) = M i i := by
  rw [Matrix.mulVec_single_one]
  simp [dotProduct, Pi.single_apply, Matrix.col_apply]

theorem quadratic_add_single (M : Matrix V V ℝ) (hM : M.IsSymm) (i j : V) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1))
      = M i i + M j j + 2 * M i j := by
  rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
    dotProduct_add, add_dotProduct, add_dotProduct]
  simp only [dotProduct, Pi.single_apply, Matrix.col_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hM.apply j i]
  ring

theorem eq_of_forall_quadratic (M N : Matrix V V ℝ) (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have := h (Pi.single i 1)
    simpa [quadratic_single M i, quadratic_single N i] using this
  · have h1 := h (Pi.single i 1 + Pi.single j 1)
    have h2 := h (Pi.single i 1)
    have h3 := h (Pi.single j 1)
    rw [quadratic_add_single M hM i j, quadratic_add_single N hN i j] at h1
    rw [quadratic_single M i, quadratic_single N i] at h2
    rw [quadratic_single M j, quadratic_single N j] at h3
    linarith

theorem vecMul_eq_transpose_mulVec (M : Matrix V (V × V) ℝ) (x : V → ℝ) :
    x ᵥ* M = Mᵀ *ᵥ x := by
  ext p
  simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
  exact dotProduct_comm x (fun i => M i p)

theorem inc_transpose_mulVec_apply (x : V → ℝ) (p : V × V) :
    ((inc G)ᵀ *ᵥ x) p = adjEntry G p.1 p.2 * (x p.1 - x p.2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inc]
  have hsum : ∑ a, (single a p.1 - single a p.2) * x a = x p.1 - x p.2 := by
    rw [show (∑ a, (single a p.1 - single a p.2) * x a)
        = ∑ a, (single a p.1 * x a - single a p.2 * x a) from
      Finset.sum_congr rfl (fun a _ => by rw [sub_mul])]
    rw [Finset.sum_sub_distrib, single_mul_sum, single_mul_sum]
  rw [show (∑ a, adjEntry G p.1 p.2 * (single a p.1 - single a p.2) * x a)
      = ∑ a, adjEntry G p.1 p.2 * ((single a p.1 - single a p.2) * x a) from
    Finset.sum_congr rfl (fun a _ => by ring)]
  rw [← Finset.mul_sum, hsum]

theorem inc_mul_transpose : inc G * (inc G)ᵀ = (2 : ℝ) • lap G ℝ := by
  have hsymm1 : (inc G * (inc G)ᵀ).IsSymm := by
    show (inc G * (inc G)ᵀ)ᵀ = inc G * (inc G)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymm2 : ((2 : ℝ) • lap G ℝ).IsSymm := (lap_isSymm G).smul 2
  refine eq_of_forall_quadratic _ _ hsymm1 hsymm2 (fun x => ?_)
  have hl : x ⬝ᵥ ((inc G * (inc G)ᵀ) *ᵥ x) =
      ∑ p : V × V, adjEntry G p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro p _
    rw [inc_transpose_mulVec_apply G x p]
    by_cases hadj : G.Adj p.1 p.2 <;> simp [adjEntry, hadj] <;> ring
  have hr : x ⬝ᵥ (((2 : ℝ) • lap G ℝ) *ᵥ x) =
      ∑ p : V × V, adjEntry G p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, lap_quadratic_form G x]
    ring
  rw [hl, hr]

def edgeLap : Matrix (V × V) (V × V) ℝ := (inc G)ᵀ * inc G

theorem edgeLap_posSemidef : (edgeLap G).PosSemidef :=
  posSemidef_conjTranspose_mul_self (inc G)

end Incidence

section Weighted

variable (w : V → V → ℝ)

def wdeg (i : V) : ℝ := ∑ j, w i j

def wlap : Matrix V V ℝ := fun i j => if i = j then wdeg w i - w i i else - w i j

theorem wlap_apply (i j : V) :
    wlap w i j = if i = j then wdeg w i - w i i else - w i j := rfl

theorem wlap_eq : wlap w = Matrix.diagonal (wdeg w) - Matrix.of w := by
  ext i j
  rw [wlap_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg h]; ring

theorem wlap_isSymm (hsymm : ∀ i j, w i j = w j i) : (wlap w).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, wlap_apply, wlap_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg (Ne.symm h), if_neg h, hsymm j i]

theorem wlap_isHermitian (hsymm : ∀ i j, w i j = w j i) : (wlap w).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact wlap_isSymm w hsymm

theorem wlap_row_sum (i : V) : ∑ j, wlap w i j = 0 := by
  have hpt : ∀ j, wlap w i j = (if i = j then wdeg w i else 0) - w i j := by
    intro j
    rw [wlap_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg h]; ring
  calc ∑ j, wlap w i j
      = ∑ j, ((if i = j then wdeg w i else 0) - w i j) :=
        Finset.sum_congr rfl (fun j _ => hpt j)
    _ = (∑ j, (if i = j then wdeg w i else 0)) - ∑ j, w i j := by
        rw [Finset.sum_sub_distrib]
    _ = wdeg w i - wdeg w i := by
        rw [show (∑ j, (if i = j then wdeg w i else 0)) = wdeg w i by
          rw [Finset.sum_ite_eq]; simp]
        rfl
    _ = 0 := sub_self _

theorem wlap_mulVec_one : wlap w *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simpa [Matrix.mulVec, dotProduct, Pi.one_apply] using wlap_row_sum w i

theorem wlap_quadratic_form_matrix (x : V → ℝ) :
    x ⬝ᵥ (wlap w *ᵥ x) =
      (∑ i, wdeg w i * x i * x i) - ∑ i, ∑ j, w i j * x i * x j := by
  rw [wlap_eq, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  · rw [show (Matrix.diagonal (wdeg w) *ᵥ x) = (fun i => wdeg w i * x i) from by
      ext i
      rw [Matrix.mulVec_diagonal]]
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec, Matrix.of_apply]
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem wlap_quadratic_form (hsymm : ∀ i j, w i j = w j i) (x : V → ℝ) :
    x ⬝ᵥ (wlap w *ᵥ x) =
      (1 / 2) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  rw [wlap_quadratic_form_matrix w x]
  have h := sum_quadratic_identity w (wdeg w) (fun i => rfl) hsymm x x
  have hsq : ∑ i, ∑ j, w i j * (x i - x j) ^ 2
      = ∑ i, ∑ j, w i j * (x i - x j) * (x i - x j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsq, h]
  ring

theorem wlap_posSemidef (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j) :
    (wlap w).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact wlap_isSymm w hsymm
  · rw [star_trivial, wlap_quadratic_form w hsymm x]
    have h : 0 ≤ ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hw i j) (sq_nonneg _)
    linarith

end Weighted

theorem wlap_adjEntry_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    wlap (adjEntry G) = lap G ℝ := by
  ext i j
  rw [wlap_apply, lap_apply, wdeg]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    rw [show adjEntry G i i = 0 from by simp [adjEntry]]
    simpa using adjEntry_row_sum G i
  · rw [if_neg hij, if_neg hij]
    rw [show adjEntry G i j = if G.Adj i j then 1 else 0 from rfl]
    split_ifs <;> ring

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_trace : (lap G ℝ).trace = ∑ v, (G.degree v : ℝ) := by
  simp [lap, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.trace]

theorem lap_trace_eq_two_edges : (lap G ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
  rw [lap_trace G, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

theorem lap_trace_eq_sum_eigenvalues :
    (lap G ℝ).trace = ∑ i, (lap_isHermitian G).eigenvalues i := by
  simpa using (lap_isHermitian G).trace_eq_sum_eigenvalues

theorem lap_sum_eigenvalues_eq_two_edges :
    (∑ i, (lap_isHermitian G).eigenvalues i) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← lap_trace_eq_sum_eigenvalues G, lap_trace_eq_two_edges G]

theorem lap_eigenvalues_nonneg (i : V) : 0 ≤ (lap_isHermitian G).eigenvalues i :=
  (lap_posSemidef G).eigenvalues_nonneg i

theorem lap_eigenvalues₀_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ (lap_isHermitian G).eigenvalues₀ i := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h := (lap_posSemidef G).eigenvalues_nonneg (e i)
  simpa [Matrix.IsHermitian.eigenvalues, e] using h

theorem lap_eigenvalues₀_antitone : Antitone (lap_isHermitian G).eigenvalues₀ :=
  (lap_isHermitian G).eigenvalues₀_antitone

theorem lap_mulVec_eq_zero_iff (x : V → ℝ) :
    lap G ℝ *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j :=
  G.lapMatrix_mulVec_eq_zero_iff_forall_reachable

theorem finrank_ker_lap :
    Module.finrank ℝ (LinearMap.ker (lap G ℝ).mulVecLin) =
      Fintype.card G.ConnectedComponent := by
  rw [G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  have hker : LinearMap.ker (lap G ℝ).mulVecLin = LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ)) := by
    ext x
    simp [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.toLin'_apply, lap]
  rw [hker]

theorem rank_lap :
    (lap G ℝ).rank = Fintype.card V - Fintype.card G.ConnectedComponent := by
  have hrank := LinearMap.finrank_range_add_finrank_ker ((lap G ℝ).mulVecLin)
  rw [finrank_ker_lap G, Module.finrank_fintype_fun_eq_card] at hrank
  have hrank' : (lap G ℝ).rank + Fintype.card G.ConnectedComponent = Fintype.card V := by
    simpa [Matrix.rank] using hrank
  omega

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev lapEigenEnd : Module.End ℝ (V → ℝ) := Matrix.mulVecLin (lap G ℝ)

abbrev lapComplEnd : Module.End ℝ (V → ℝ) := Matrix.mulVecLin (lap (Gᶜ) ℝ)

def allOnes : Matrix V V ℝ := Matrix.of fun _ _ => 1

theorem allOnes_apply (i j : V) : allOnes i j = (1 : ℝ) := rfl

theorem allOnes_mulVec (x : V → ℝ) :
    allOnes *ᵥ x = (∑ i, x i) • (1 : V → ℝ) := by
  ext j
  simp [allOnes, Matrix.mulVec, dotProduct, Finset.sum_mul, Pi.smul_apply]

theorem lap_add_lap_compl :
    lap G ℝ + lap (Gᶜ) ℝ =
      (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - allOnes := by
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnes_apply]
  by_cases hij : i = j
  · subst hij
    rw [lap_diag, lap_diag, if_pos rfl]
    rw [show (Gᶜ).degree i = Fintype.card V - 1 - G.degree i from G.degree_compl i]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hle : G.degree i ≤ Fintype.card V - 1 := by
      have := G.degree_lt_card_verts i
      omega
    rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    push_cast
    ring
  · rw [lap_offdiag G hij, lap_offdiag (Gᶜ) hij, if_neg hij]
    by_cases h : G.Adj i j
    · have hc : ¬ (Gᶜ).Adj i j := by
        rw [SimpleGraph.compl_adj]
        exact fun hp => hp.2 h
      rw [if_pos h, if_neg hc]
      ring
    · have hc : (Gᶜ).Adj i j := by
        rw [SimpleGraph.compl_adj]
        exact ⟨hij, h⟩
      rw [if_neg h, if_pos hc]
      ring

theorem lap_compl_mulVec_of_sum_zero {x : V → ℝ} (hx : ∑ i, x i = 0) :
    lap (Gᶜ) ℝ *ᵥ x = (Fintype.card V : ℝ) • x - lap G ℝ *ᵥ x := by
  have hmat : lap (Gᶜ) ℝ =
      (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - allOnes - lap G ℝ := by
    rw [← lap_add_lap_compl G]
    abel
  rw [hmat, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, allOnes_mulVec, hx, zero_smul, sub_zero]

theorem lap_compl_mulVec (x : V → ℝ) :
    lap (Gᶜ) ℝ *ᵥ x = (Fintype.card V : ℝ) • x - allOnes *ᵥ x - lap G ℝ *ᵥ x := by
  have hmat : lap (Gᶜ) ℝ =
      (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - allOnes - lap G ℝ := by
    rw [← lap_add_lap_compl G]
    abel
  rw [hmat, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem lap_col_sum (j : V) : ∑ i, lap G ℝ i j = 0 := by
  rw [show (∑ i, lap G ℝ i j) = ∑ i, lap G ℝ j i from
    Finset.sum_congr rfl (fun i _ => ((lap_isSymm G).apply i j).symm)]
  exact lap_row_sum G j

theorem lap_sum_mulVec_apply (x : V → ℝ) : ∑ i, (lap G ℝ *ᵥ x) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, lap_col_sum G j, zero_mul]

theorem sum_eq_zero_of_mulVec_smul {M : Matrix V V ℝ} (hM : M.IsSymm)
    (hrow : ∀ i, ∑ j, M i j = 0) {x : V → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hx : M *ᵥ x = t • x) : ∑ i, x i = 0 := by
  have h0 : ∑ i, (M *ᵥ x) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    have : ∑ i, M i j = 0 := by
      rw [show (∑ i, M i j) = ∑ i, M j i from
        Finset.sum_congr rfl (fun i _ => (hM.apply i j).symm)]
      exact hrow j
    rw [this, zero_mul]
  have h1 : ∑ i, (M *ᵥ x) i = ∑ i, (t • x) i := by rw [hx]
  rw [h0] at h1
  have : t * ∑ i, x i = 0 := by
    simpa [Pi.smul_apply, Finset.mul_sum] using h1.symm
  exact (mul_eq_zero.mp this).resolve_left ht

theorem eigenspace_compl_eq (t : ℝ) (ht : t ≠ 0)
    (hnt : (Fintype.card V : ℝ) - t ≠ 0) :
    (lapComplEnd G).eigenspace t =
      (lapEigenEnd G).eigenspace ((Fintype.card V : ℝ) - t) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    have hsum : ∑ i, x i = 0 :=
      sum_eq_zero_of_mulVec_smul (lap_isSymm (Gᶜ)) (fun i => lap_row_sum (Gᶜ) i) ht hx
    have h := lap_compl_mulVec_of_sum_zero G hsum
    rw [hx] at h
    rw [eq_comm] at h
    have : lap G ℝ *ᵥ x = (Fintype.card V : ℝ) • x - t • x := by
      rw [← h]; abel
    rwa [← sub_smul] at this
  · intro hx
    have hcoords : ∑ i, (lap G ℝ *ᵥ x) i = 0 := lap_sum_mulVec_apply G x
    rw [hx] at hcoords
    have hsmul : ((Fintype.card V : ℝ) - t) * (∑ i, x i) = 0 := by
      simpa [Pi.smul_apply, Finset.mul_sum] using hcoords
    have hsum : ∑ i, x i = 0 := (mul_eq_zero.mp hsmul).resolve_left hnt
    have h := lap_compl_mulVec_of_sum_zero G hsum
    rw [h, hx, sub_smul]
    abel

theorem hasEigenvalue_compl_iff {t : ℝ} (ht : t ≠ 0)
    (hnt : (Fintype.card V : ℝ) - t ≠ 0) :
    (lapComplEnd G).HasEigenvalue t ↔
      (lapEigenEnd G).HasEigenvalue ((Fintype.card V : ℝ) - t) := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    eigenspace_compl_eq G t ht hnt]

theorem sum_eq_zero_of_lap_eigen_n [Nonempty V] {x : V → ℝ}
    (hx : lap G ℝ *ᵥ x = (Fintype.card V : ℝ) • x) : ∑ i, x i = 0 := by
  have h0 : ∑ i, (lap G ℝ *ᵥ x) i = 0 := lap_sum_mulVec_apply G x
  rw [hx] at h0
  have h1 : (Fintype.card V : ℝ) * ∑ i, x i = 0 := by
    rw [Finset.mul_sum]
    simpa [Pi.smul_apply] using h0
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  exact (mul_eq_zero.mp h1).resolve_left hn

def sumLM : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem finrank_ker_sumLM [Nonempty V] :
    Module.finrank ℝ (LinearMap.ker (sumLM (V := V))) = Fintype.card V - 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  have hsurj : Function.Surjective (sumLM (V := V)) := by
    intro c
    refine ⟨fun _ => c / (Fintype.card V : ℝ), ?_⟩
    simp only [sumLM, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumLM (V := V))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at hrn
  omega

theorem ker_lap_compl_sup_ker_sumLM_eq_top [Nonempty V] :
    LinearMap.ker (lap (Gᶜ) ℝ).mulVecLin ⊔ LinearMap.ker (sumLM (V := V)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [Submodule.mem_sup]
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : n ≠ 0 := by
    have h : 0 < Fintype.card V := Fintype.card_pos
    rw [hn_def]
    exact_mod_cast h.ne'
  set c : ℝ := (∑ i, x i) / n with hc_def
  refine ⟨c • (1 : V → ℝ), ?_, x - c • (1 : V → ℝ), ?_, by abel⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_smul, lap_mulVec_one,
      smul_zero]
  · rw [LinearMap.mem_ker, map_sub, map_smul]
    simp only [sumLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    rw [hc_def, hn_def]
    field_simp
    ring

theorem eigenspace_lap_n_eq [Nonempty V] :
    (lapEigenEnd G).eigenspace (Fintype.card V : ℝ) =
      LinearMap.ker (lap (Gᶜ) ℝ).mulVecLin ⊓ LinearMap.ker (sumLM (V := V)) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    have hsum := sum_eq_zero_of_lap_eigen_n G hx
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker]
      have h := lap_compl_mulVec G x
      rw [allOnes_mulVec, hsum, zero_smul, hx] at h
      simpa using h
    · rw [LinearMap.mem_ker]
      simpa [sumLM] using hsum
  · intro hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1
    rw [LinearMap.mem_ker] at h2
    have hsum : ∑ i, x i = 0 := by simpa [sumLM] using h2
    have h := lap_compl_mulVec G x
    rw [allOnes_mulVec, hsum, zero_smul, h1] at h
    rw [eq_comm] at h
    exact (sub_eq_zero.mp (by simpa using h)).symm

theorem finrank_eigenspace_n [Nonempty V] :
    Module.finrank ℝ ((lapEigenEnd G).eigenspace (Fintype.card V : ℝ)) =
      Fintype.card (Gᶜ).ConnectedComponent - 1 := by
  rw [eigenspace_lap_n_eq]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (lap (Gᶜ) ℝ).mulVecLin) (LinearMap.ker (sumLM (V := V)))
  rw [ker_lap_compl_sup_ker_sumLM_eq_top, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_ker_lap, finrank_ker_sumLM] at hdim
  have hV : 0 < Fintype.card V := Fintype.card_pos
  omega

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map (fun v => G.degree v)

def degreeSeq (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (degreeMultiset G).sort (· ≥ ·)

noncomputable def independenceNumber : ℕ := (Gᶜ).cliqueNum

noncomputable def distMatrix : Matrix V V ℕ := fun i j => G.dist i j

noncomputable def wienerIndex : ℕ := (∑ i, ∑ j, G.dist i j) / 2

noncomputable def spanningTreeCount : ℕ := by
  classical
  exact Fintype.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

noncomputable def laplacianPermanent : ℝ := (lap G ℝ).permanent

noncomputable def immanant (χ : Equiv.Perm V → ℝ) (A : Matrix V V ℝ) : ℝ :=
  ∑ σ : Equiv.Perm V, χ σ * ∏ i, A (σ i) i

theorem immanant_one_eq_permanent (A : Matrix V V ℝ) :
    immanant (fun _ => (1 : ℝ)) A = A.permanent := by
  simp [immanant, Matrix.permanent]

noncomputable def permanentalPoly : Polynomial ℝ :=
  Matrix.permanent (fun i j =>
    (if i = j then Polynomial.X else 0) - Polynomial.C (lap G ℝ i j))

def numProperColorings (k : ℕ) : ℕ :=
  Fintype.card {c : V → Fin k // ∀ i j : V, G.Adj i j → c i ≠ c j}

def IsLaplacianIntegral : Prop := ∀ i, ∃ k : ℤ, (lap_isHermitian G).eigenvalues i = (k : ℝ)

def IsLaplacianCospectral (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Prop :=
  (lap G ℝ).charpoly = (lap H ℝ).charpoly

def Majorizes (a b : List ℝ) : Prop :=
  a.length = b.length ∧
    (∀ k : ℕ, k ≤ a.length → (b.take k).sum ≤ (a.take k).sum) ∧
    a.sum = b.sum

section Operations

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

def join : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | _, _ => True
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact G.symm.symm u v h
    · trivial
    · trivial
    · exact H.symm.symm u v h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact H.loopless.irrefl u h⟩

def cartesianProduct : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, H.symm.symm j j' h2⟩
    · exact Or.inr ⟨G.symm.symm i i' h1, h2.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, j⟩ h
    rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact H.loopless.irrefl j h2
    · exact G.loopless.irrefl i h1⟩

end Operations

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

def sumGraph : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | _, _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact G.symm.symm u v h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact H.symm.symm u v h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact H.loopless.irrefl u h⟩

noncomputable instance : DecidableRel (sumGraph G H).Adj := Classical.decRel _

@[simp]
theorem sumGraph_adj_inl (a b : V) :
    (sumGraph G H).Adj (Sum.inl a) (Sum.inl b) = G.Adj a b := rfl

@[simp]
theorem sumGraph_adj_inr (a b : W) :
    (sumGraph G H).Adj (Sum.inr a) (Sum.inr b) = H.Adj a b := rfl

@[simp]
theorem sumGraph_adj_inl_inr (a : V) (b : W) :
    (sumGraph G H).Adj (Sum.inl a) (Sum.inr b) = False := rfl

@[simp]
theorem sumGraph_adj_inr_inl (a : W) (b : V) :
    (sumGraph G H).Adj (Sum.inr a) (Sum.inl b) = False := rfl

def neighborEquivInl (a : V) :
    (sumGraph G H).neighborSet (Sum.inl a) ≃ G.neighborSet a where
  toFun x := by
    rcases x with ⟨y, hy⟩
    cases y with
    | inl v => exact ⟨v, hy⟩
    | inr v => exact absurd hy (by simp [sumGraph])
  invFun x := ⟨Sum.inl x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨y, hy⟩
    cases y with
    | inl v => rfl
    | inr v => exact absurd hy (by simp [sumGraph])
  right_inv x := rfl

def neighborEquivInr (a : W) :
    (sumGraph G H).neighborSet (Sum.inr a) ≃ H.neighborSet a where
  toFun x := by
    rcases x with ⟨y, hy⟩
    cases y with
    | inl v => exact absurd hy (by simp [sumGraph])
    | inr v => exact ⟨v, hy⟩
  invFun x := ⟨Sum.inr x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨y, hy⟩
    cases y with
    | inl v => exact absurd hy (by simp [sumGraph])
    | inr v => rfl
  right_inv x := rfl

theorem degree_sum_inl (a : V) : (sumGraph G H).degree (Sum.inl a) = G.degree a := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquivInl G H a)

theorem degree_sum_inr (a : W) : (sumGraph G H).degree (Sum.inr a) = H.degree a := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquivInr G H a)

theorem lap_sum_apply_inl (a b : V) :
    lap (sumGraph G H) ℝ (Sum.inl a) (Sum.inl b) = lap G ℝ a b := by
  by_cases h : a = b
  · subst h
    rw [lap_diag, lap_diag, degree_sum_inl]
  · have hne : (Sum.inl a : V ⊕ W) ≠ Sum.inl b := fun h' => h (Sum.inl.inj h')
    rw [lap_offdiag _ hne, lap_offdiag G h]
    by_cases hadj : G.Adj a b <;> simp [sumGraph_adj_inl, hadj]

theorem lap_sum_apply_inr (a b : W) :
    lap (sumGraph G H) ℝ (Sum.inr a) (Sum.inr b) = lap H ℝ a b := by
  by_cases h : a = b
  · subst h
    rw [lap_diag, lap_diag, degree_sum_inr]
  · have hne : (Sum.inr a : V ⊕ W) ≠ Sum.inr b := fun h' => h (Sum.inr.inj h')
    rw [lap_offdiag _ hne, lap_offdiag H h]
    by_cases hadj : H.Adj a b <;> simp [sumGraph_adj_inr, hadj]

theorem lap_sum_apply_inl_inr (a : V) (b : W) :
    lap (sumGraph G H) ℝ (Sum.inl a) (Sum.inr b) = 0 := by
  rw [lap_offdiag _ (by simp)]
  rw [if_neg (by simp)]

theorem lap_sum_apply_inr_inl (a : W) (b : V) :
    lap (sumGraph G H) ℝ (Sum.inr a) (Sum.inl b) = 0 := by
  rw [lap_offdiag _ (by simp)]
  rw [if_neg (by simp)]

section Spectrum

noncomputable abbrev endG : Module.End ℝ (V → ℝ) := Matrix.mulVecLin (lap G ℝ)

noncomputable abbrev endH : Module.End ℝ (W → ℝ) := Matrix.mulVecLin (lap H ℝ)

noncomputable abbrev endSum : Module.End ℝ (V ⊕ W → ℝ) := Matrix.mulVecLin (lap (sumGraph G H) ℝ)

theorem mulVec_sum_inl (x : V ⊕ W → ℝ) (a : V) :
    (lap (sumGraph G H) ℝ *ᵥ x) (Sum.inl a) = (lap G ℝ *ᵥ (fun v => x (Sum.inl v))) a := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [show (∑ v : V, lap (sumGraph G H) ℝ (Sum.inl a) (Sum.inl v) * x (Sum.inl v))
      = ∑ v : V, lap G ℝ a v * x (Sum.inl v) from by
    apply Finset.sum_congr rfl
    intro v _
    rw [lap_sum_apply_inl]]
  rw [show (∑ v : W, lap (sumGraph G H) ℝ (Sum.inl a) (Sum.inr v) * x (Sum.inr v)) = 0 from by
    apply Finset.sum_eq_zero
    intro v _
    rw [lap_sum_apply_inl_inr, zero_mul]]
  rw [add_zero]

theorem mulVec_sum_inr (x : V ⊕ W → ℝ) (b : W) :
    (lap (sumGraph G H) ℝ *ᵥ x) (Sum.inr b) = (lap H ℝ *ᵥ (fun v => x (Sum.inr v))) b := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [show (∑ v : V, lap (sumGraph G H) ℝ (Sum.inr b) (Sum.inl v) * x (Sum.inl v)) = 0 from by
    apply Finset.sum_eq_zero
    intro v _
    rw [lap_sum_apply_inr_inl, zero_mul]]
  rw [show (∑ v : W, lap (sumGraph G H) ℝ (Sum.inr b) (Sum.inr v) * x (Sum.inr v))
      = ∑ v : W, lap H ℝ b v * x (Sum.inr v) from by
    apply Finset.sum_congr rfl
    intro v _
    rw [lap_sum_apply_inr]]
  rw [zero_add]

theorem hasEigenvalue_sum_iff (t : ℝ) :
    (endSum G H).HasEigenvalue t ↔ (endG G).HasEigenvalue t ∨ (endH H).HasEigenvalue t := by
  constructor
  · intro hμ
    obtain ⟨x, hxmem, hxne⟩ := hμ.exists_hasEigenvector
    have hxeq : (endSum G H) x = t • x :=
      (show (endSum G H).HasEigenvector t x from ⟨hxmem, hxne⟩).apply_eq_smul
    by_cases hx1 : (fun v => x (Sum.inl v)) = 0
    · right
      have hx2ne : (fun v => x (Sum.inr v)) ≠ 0 := by
        intro hx2
        apply hxne
        ext i
        cases i with
        | inl v => exact congrFun hx1 v
        | inr v => exact congrFun hx2 v
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun v => x (Sum.inr v)) ⟨?_, hx2ne⟩
      rw [Module.End.mem_eigenspace_iff]
      ext b
      have h := congrFun hxeq (Sum.inr b)
      rw [Matrix.mulVecLin_apply, mulVec_sum_inr] at h
      simpa [Pi.smul_apply, Matrix.mulVecLin_apply] using h
    · left
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun v => x (Sum.inl v)) ⟨?_, hx1⟩
      rw [Module.End.mem_eigenspace_iff]
      ext a
      have h := congrFun hxeq (Sum.inl a)
      rw [Matrix.mulVecLin_apply, mulVec_sum_inl] at h
      simpa [Pi.smul_apply, Matrix.mulVecLin_apply] using h
  · rintro (hμ | hμ)
    · obtain ⟨x, hxmem, hxne⟩ := hμ.exists_hasEigenvector
      have hxeq : (endG G) x = t • x :=
        (show (endG G).HasEigenvector t x from ⟨hxmem, hxne⟩).apply_eq_smul
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := Sum.elim x 0) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        ext i
        rw [Matrix.mulVecLin_apply]
        cases i with
        | inl a =>
          rw [mulVec_sum_inl]
          simp only [Sum.elim_inl]
          have h := congrFun hxeq a
          rw [Matrix.mulVecLin_apply] at h
          simpa [Pi.smul_apply] using h
        | inr b =>
          rw [mulVec_sum_inr]
          simp [Pi.smul_apply, Sum.elim, Matrix.mulVec, dotProduct]
      · intro hy
        apply hxne
        ext v
        have := congrFun hy (Sum.inl v)
        simpa [Sum.elim] using this
    · obtain ⟨x, hxmem, hxne⟩ := hμ.exists_hasEigenvector
      have hxeq : (endH H) x = t • x :=
        (show (endH H).HasEigenvector t x from ⟨hxmem, hxne⟩).apply_eq_smul
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := Sum.elim 0 x) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        ext i
        rw [Matrix.mulVecLin_apply]
        cases i with
        | inl a =>
          rw [mulVec_sum_inl]
          simp [Pi.smul_apply, Sum.elim, Matrix.mulVec, dotProduct]
        | inr b =>
          rw [mulVec_sum_inr]
          simp only [Sum.elim_inr]
          have h := congrFun hxeq b
          rw [Matrix.mulVecLin_apply] at h
          simpa [Pi.smul_apply] using h
      · intro hy
        apply hxne
        ext v
        have := congrFun hy (Sum.inr v)
        simpa [Sum.elim] using this

end Spectrum

section Join

variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

@[simp] theorem join_adj_inl (a b : V) :
    (join G H).Adj (Sum.inl a) (Sum.inl b) = G.Adj a b := rfl

@[simp] theorem join_adj_inr (a b : W) :
    (join G H).Adj (Sum.inr a) (Sum.inr b) = H.Adj a b := rfl

@[simp] theorem join_adj_inl_inr (a : V) (b : W) :
    (join G H).Adj (Sum.inl a) (Sum.inr b) = True := rfl

@[simp] theorem join_adj_inr_inl (a : W) (b : V) :
    (join G H).Adj (Sum.inr a) (Sum.inl b) = True := rfl

noncomputable instance : DecidableRel (join G H).Adj := Classical.decRel _

noncomputable abbrev endJoin : Module.End ℝ (V ⊕ W → ℝ) := Matrix.mulVecLin (lap (join G H) ℝ)

def joinNeighborEquivInl (a : V) :
    (join G H).neighborSet (Sum.inl a) ≃ G.neighborSet a ⊕ W where
  toFun x := by
    rcases x with ⟨y, hy⟩
    cases y with
    | inl v => exact Sum.inl ⟨v, hy⟩
    | inr v => exact Sum.inr v
  invFun x := match x with
    | Sum.inl y => ⟨Sum.inl y.1, y.2⟩
    | Sum.inr w => ⟨Sum.inr w, trivial⟩
  left_inv x := by
    rcases x with ⟨y, hy⟩
    cases y <;> rfl
  right_inv x := by
    rcases x with (⟨v, hv⟩ | w) <;> rfl

def joinNeighborEquivInr (a : W) :
    (join G H).neighborSet (Sum.inr a) ≃ H.neighborSet a ⊕ V where
  toFun x := by
    rcases x with ⟨y, hy⟩
    cases y with
    | inl v => exact Sum.inr v
    | inr v => exact Sum.inl ⟨v, hy⟩
  invFun x := match x with
    | Sum.inl y => ⟨Sum.inr y.1, y.2⟩
    | Sum.inr w => ⟨Sum.inl w, trivial⟩
  left_inv x := by
    rcases x with ⟨y, hy⟩
    cases y <;> rfl
  right_inv x := by
    rcases x with (⟨v, hv⟩ | w) <;> rfl

theorem join_degree_inl (a : V) :
    (join G H).degree (Sum.inl a) = G.degree a + Fintype.card W := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (joinNeighborEquivInl G H a), Fintype.card_sum]

theorem join_degree_inr (a : W) :
    (join G H).degree (Sum.inr a) = H.degree a + Fintype.card V := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (joinNeighborEquivInr G H a), Fintype.card_sum]

theorem join_lap_inl (a b : V) :
    lap (join G H) ℝ (Sum.inl a) (Sum.inl b) =
      (if a = b then (Fintype.card W : ℝ) else 0) + lap G ℝ a b := by
  by_cases h : a = b
  · subst h
    rw [lap_diag, join_degree_inl, lap_diag]
    simp
    ring
  · rw [lap_offdiag _ (by simp [h]), lap_offdiag G h]
    by_cases hadj : G.Adj a b <;> simp [h, hadj]

theorem join_lap_inr (a b : W) :
    lap (join G H) ℝ (Sum.inr a) (Sum.inr b) =
      (if a = b then (Fintype.card V : ℝ) else 0) + lap H ℝ a b := by
  by_cases h : a = b
  · subst h
    rw [lap_diag, join_degree_inr, lap_diag]
    simp
    ring
  · rw [lap_offdiag _ (by simp [h]), lap_offdiag H h]
    by_cases hadj : H.Adj a b <;> simp [h, hadj]

theorem join_lap_cross (a : V) (b : W) :
    lap (join G H) ℝ (Sum.inl a) (Sum.inr b) = -1 := by
  rw [lap_offdiag _ (by simp)]
  simp

theorem join_lap_cross' (a : W) (b : V) :
    lap (join G H) ℝ (Sum.inr a) (Sum.inl b) = -1 := by
  rw [lap_offdiag _ (by simp)]
  simp

theorem join_mulVec_lift_inl (x : V → ℝ) (a : V) :
    (lap (join G H) ℝ *ᵥ Sum.elim x (0 : W → ℝ)) (Sum.inl a) =
      (lap G ℝ *ᵥ x) a + (Fintype.card W : ℝ) * x a := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcross : (∑ v : W, lap (join G H) ℝ (Sum.inl a) (Sum.inr v) *
      Sum.elim x (0 : W → ℝ) (Sum.inr v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [join_lap_cross]
    simp [Sum.elim]
  have hleft : ∑ v : V, lap (join G H) ℝ (Sum.inl a) (Sum.inl v) *
        Sum.elim x (0 : W → ℝ) (Sum.inl v) =
      ∑ v : V, ((lap G ℝ a v * x v) +
        (if a = v then (Fintype.card W : ℝ) * x v else 0)) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [join_lap_inl, Sum.elim_inl]
    by_cases hv : a = v
    · subst hv; simp; ring
    · simp [hv]
  rw [hcross, hleft, add_zero, Finset.sum_add_distrib]
  have hA : ∑ v : V, lap G ℝ a v * x v = (lap G ℝ *ᵥ x) a := by
    rw [Matrix.mulVec, dotProduct]
  rw [hA, Finset.sum_ite_eq]
  simp

theorem join_mulVec_lift_inr (x : V → ℝ) (b : W) :
    (lap (join G H) ℝ *ᵥ Sum.elim x (0 : W → ℝ)) (Sum.inr b) = - ∑ v, x v := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [show (∑ v : V, lap (join G H) ℝ (Sum.inr b) (Sum.inl v) * Sum.elim x (0 : W → ℝ) (Sum.inl v))
      = - ∑ v, x v from by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [join_lap_cross', Sum.elim_inl]; ring]
  rw [show (∑ w : W, lap (join G H) ℝ (Sum.inr b) (Sum.inr w) * Sum.elim x (0 : W → ℝ) (Sum.inr w)) = 0 from by
    apply Finset.sum_eq_zero
    intro w _
    simp [Sum.elim]]
  rw [add_zero]

theorem hasEigenvalue_join_of_hasEigenvalue {lam : ℝ}
    (hlam : (endG G).HasEigenvalue lam) (hlam0 : lam ≠ 0) :
    (endJoin G H).HasEigenvalue ((Fintype.card W : ℝ) + lam) := by
  obtain ⟨x, hxmem, hxne⟩ := hlam.exists_hasEigenvector
  have hxeq : (endG G) x = lam • x :=
    (show (endG G).HasEigenvector lam x from ⟨hxmem, hxne⟩).apply_eq_smul
  have hxmat : (lap G ℝ *ᵥ x) = lam • x := by
    rwa [Matrix.mulVecLin_apply] at hxeq
  have hsum : ∑ v, x v = 0 := by
    have h1 := lap_sum_mulVec_apply G x
    rw [hxmat] at h1
    have h2 : lam * (∑ v, x v) = 0 := by
      rw [Finset.mul_sum]
      simpa [Pi.smul_apply] using h1
    exact (mul_eq_zero.mp h2).resolve_left hlam0
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Sum.elim x (0 : W → ℝ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    rw [Matrix.mulVecLin_apply]
    cases i with
    | inl a =>
      rw [join_mulVec_lift_inl, hxmat]
      simp [Pi.smul_apply, Sum.elim]
      ring
    | inr b =>
      rw [join_mulVec_lift_inr, hsum]
      simp [Pi.smul_apply, Sum.elim]
  · intro hy
    apply hxne
    ext v
    have := congrFun hy (Sum.inl v)
    simpa [Sum.elim] using this

theorem join_mulVec_liftR_inl (x : W → ℝ) (a : V) :
    (lap (join G H) ℝ *ᵥ Sum.elim (0 : V → ℝ) x) (Sum.inl a) = - ∑ w, x w := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [show (∑ v : V, lap (join G H) ℝ (Sum.inl a) (Sum.inl v) *
      Sum.elim (0 : V → ℝ) x (Sum.inl v)) = 0 from by
    apply Finset.sum_eq_zero
    intro v _
    simp [Sum.elim]]
  rw [show (∑ w : W, lap (join G H) ℝ (Sum.inl a) (Sum.inr w) *
      Sum.elim (0 : V → ℝ) x (Sum.inr w)) = - ∑ w, x w from by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [join_lap_cross, Sum.elim_inr]
    ring]
  rw [zero_add]

theorem join_mulVec_liftR_inr (x : W → ℝ) (b : W) :
    (lap (join G H) ℝ *ᵥ Sum.elim (0 : V → ℝ) x) (Sum.inr b) =
      (lap H ℝ *ᵥ x) b + (Fintype.card V : ℝ) * x b := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcross : (∑ v : V, lap (join G H) ℝ (Sum.inr b) (Sum.inl v) *
      Sum.elim (0 : V → ℝ) x (Sum.inl v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp [Sum.elim]
  have hright : ∑ w : W, lap (join G H) ℝ (Sum.inr b) (Sum.inr w) *
        Sum.elim (0 : V → ℝ) x (Sum.inr w) =
      ∑ w : W, ((lap H ℝ b w * x w) +
        (if b = w then (Fintype.card V : ℝ) * x w else 0)) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [join_lap_inr, Sum.elim_inr]
    by_cases hw : b = w
    · subst hw; simp; ring
    · simp [hw]
  rw [hcross, hright, zero_add, Finset.sum_add_distrib]
  have hA : ∑ w : W, lap H ℝ b w * x w = (lap H ℝ *ᵥ x) b := by
    rw [Matrix.mulVec, dotProduct]
  rw [hA, Finset.sum_ite_eq]
  simp

theorem hasEigenvalue_join_of_hasEigenvalue_right {mu : ℝ}
    (hmu : (endH H).HasEigenvalue mu) (hmu0 : mu ≠ 0) :
    (endJoin G H).HasEigenvalue ((Fintype.card V : ℝ) + mu) := by
  obtain ⟨x, hxmem, hxne⟩ := hmu.exists_hasEigenvector
  have hxeq : (endH H) x = mu • x :=
    (show (endH H).HasEigenvector mu x from ⟨hxmem, hxne⟩).apply_eq_smul
  have hxmat : (lap H ℝ *ᵥ x) = mu • x := by
    rwa [Matrix.mulVecLin_apply] at hxeq
  have hsum : ∑ w, x w = 0 := by
    have h1 := lap_sum_mulVec_apply H x
    rw [hxmat] at h1
    have h2 : mu * (∑ w, x w) = 0 := by
      rw [Finset.mul_sum]
      simpa [Pi.smul_apply] using h1
    exact (mul_eq_zero.mp h2).resolve_left hmu0
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Sum.elim (0 : V → ℝ) x) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    rw [Matrix.mulVecLin_apply]
    cases i with
    | inl a =>
      rw [join_mulVec_liftR_inl, hsum]
      simp [Pi.smul_apply, Sum.elim]
    | inr b =>
      rw [join_mulVec_liftR_inr, hxmat]
      simp [Pi.smul_apply, Sum.elim]
      ring
  · intro hy
    apply hxne
    ext v
    have := congrFun hy (Sum.inr v)
    simpa [Sum.elim] using this

theorem hasEigenvalue_join_zero [Nonempty V] :
    (endJoin G H).HasEigenvalue 0 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : V ⊕ W → ℝ)) ⟨?_, one_ne_zero⟩
  rw [Module.End.mem_eigenspace_iff, zero_smul, Matrix.mulVecLin_apply]
  exact lap_mulVec_one (join G H)

theorem join_row_sum_inl (a : V) :
    ∑ v : V, lap (join G H) ℝ (Sum.inl a) (Sum.inl v) = (Fintype.card W : ℝ) := by
  rw [Finset.sum_congr rfl (fun v _ => join_lap_inl G H a v)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, lap_row_sum G]
  simp

theorem join_row_sum_inr (a : W) :
    ∑ w : W, lap (join G H) ℝ (Sum.inr a) (Sum.inr w) = (Fintype.card V : ℝ) := by
  rw [Finset.sum_congr rfl (fun w _ => join_lap_inr G H a w)]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, lap_row_sum H]
  simp

theorem hasEigenvalue_join_top [Nonempty V] [Nonempty W] :
    (endJoin G H).HasEigenvalue ((Fintype.card V : ℝ) + Fintype.card W) := by
  let x : V ⊕ W → ℝ :=
    Sum.elim (fun _ => (Fintype.card W : ℝ)) (fun _ => -(Fintype.card V : ℝ))
  have hxne : x ≠ 0 := by
    intro h
    have h1 : x (Sum.inl (Classical.arbitrary V)) = 0 := congrFun h _
    simp [x] at h1
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hxne⟩
  rw [Module.End.mem_eigenspace_iff]
  ext i
  rw [Matrix.mulVecLin_apply]
  cases i with
  | inl a =>
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hxL : ∀ v : V, x (Sum.inl v) = (Fintype.card W : ℝ) := fun v => rfl
    have hxR : ∀ w : W, x (Sum.inr w) = -(Fintype.card V : ℝ) := fun w => rfl
    have hsum1 : ∑ v : V, lap (join G H) ℝ (Sum.inl a) (Sum.inl v) * x (Sum.inl v) =
        (Fintype.card W : ℝ) * (Fintype.card W : ℝ) := by
      rw [show (∑ v : V, lap (join G H) ℝ (Sum.inl a) (Sum.inl v) * x (Sum.inl v)) =
          (∑ v : V, lap (join G H) ℝ (Sum.inl a) (Sum.inl v)) * (Fintype.card W : ℝ) from by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        rw [hxL]]
      rw [join_row_sum_inl]
    have hsum2 : ∑ w : W, lap (join G H) ℝ (Sum.inl a) (Sum.inr w) * x (Sum.inr w) =
        (Fintype.card W : ℝ) * (Fintype.card V : ℝ) := by
      rw [show (∑ w : W, lap (join G H) ℝ (Sum.inl a) (Sum.inr w) * x (Sum.inr w)) =
          (∑ w : W, lap (join G H) ℝ (Sum.inl a) (Sum.inr w)) * (-(Fintype.card V : ℝ)) from by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _
        rw [hxR]]
      rw [show (∑ w : W, lap (join G H) ℝ (Sum.inl a) (Sum.inr w)) = -(Fintype.card W : ℝ) from by
        rw [Finset.sum_congr rfl (fun w _ => join_lap_cross G H a w)]
        simp]
      ring
    rw [hsum1, hsum2]
    show (Fintype.card W : ℝ) * (Fintype.card W : ℝ) +
        (Fintype.card W : ℝ) * (Fintype.card V : ℝ) =
      ((Fintype.card V : ℝ) + Fintype.card W) * (Fintype.card W : ℝ)
    ring
  | inr b =>
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hxL : ∀ v : V, x (Sum.inl v) = (Fintype.card W : ℝ) := fun v => rfl
    have hxR : ∀ w : W, x (Sum.inr w) = -(Fintype.card V : ℝ) := fun w => rfl
    have hsum1 : ∑ v : V, lap (join G H) ℝ (Sum.inr b) (Sum.inl v) * x (Sum.inl v) =
        -(Fintype.card W : ℝ) * (Fintype.card V : ℝ) := by
      rw [show (∑ v : V, lap (join G H) ℝ (Sum.inr b) (Sum.inl v) * x (Sum.inl v)) =
          (∑ v : V, lap (join G H) ℝ (Sum.inr b) (Sum.inl v)) * (Fintype.card W : ℝ) from by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        rw [hxL]]
      rw [show (∑ v : V, lap (join G H) ℝ (Sum.inr b) (Sum.inl v)) = -(Fintype.card V : ℝ) from by
        rw [Finset.sum_congr rfl (fun v _ => join_lap_cross' G H b v)]
        simp]
      ring
    have hsum2 : ∑ w : W, lap (join G H) ℝ (Sum.inr b) (Sum.inr w) * x (Sum.inr w) =
        (Fintype.card V : ℝ) * (-(Fintype.card V : ℝ)) := by
      rw [show (∑ w : W, lap (join G H) ℝ (Sum.inr b) (Sum.inr w) * x (Sum.inr w)) =
          (∑ w : W, lap (join G H) ℝ (Sum.inr b) (Sum.inr w)) * (-(Fintype.card V : ℝ)) from by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _
        rw [hxR]]
      rw [join_row_sum_inr]
    rw [hsum1, hsum2]
    simp [x, Sum.elim, Pi.smul_apply]
    ring

end Join

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

theorem connected_iff_card_connectedComponent_eq_one [Nonempty V] :
    G.Connected ↔ Fintype.card G.ConnectedComponent = 1 := by
  constructor
  · intro h
    rw [Fintype.card_eq_one_iff]
    refine ⟨G.connectedComponentMk (Classical.arbitrary V), ?_⟩
    intro c
    refine Quot.ind (β := fun c => c = G.connectedComponentMk (Classical.arbitrary V)) ?_ c
    intro w
    exact SimpleGraph.ConnectedComponent.sound (h w (Classical.arbitrary V))
  · intro h
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Classical.arbitrary V, fun w => ?_⟩
    obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp h
    have h1 : G.connectedComponentMk (Classical.arbitrary V) = c := hc _
    have h2 : G.connectedComponentMk w = c := hc _
    exact SimpleGraph.ConnectedComponent.exact (by rw [h1, h2])

theorem not_connected_iff_two_le_card_connectedComponent [Nonempty V] :
    ¬ G.Connected ↔ 2 ≤ Fintype.card G.ConnectedComponent := by
  have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos
  constructor
  · intro h
    have hne : Fintype.card G.ConnectedComponent ≠ 1 :=
      fun h1 => h ((connected_iff_card_connectedComponent_eq_one G).mpr h1)
    omega
  · intro h hc
    have h1 : Fintype.card G.ConnectedComponent = 1 :=
      (connected_iff_card_connectedComponent_eq_one G).mp hc
    omega

theorem hasEigenvalue_lap_zero [Nonempty V] :
    (lapEigenEnd G).HasEigenvalue 0 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : V → ℝ)) ⟨?_, one_ne_zero⟩
  rw [Module.End.mem_eigenspace_iff, zero_smul, Matrix.mulVecLin_apply]
  exact lap_mulVec_one G

theorem compl_compl_eq : (Gᶜ)ᶜ = G := by
  ext v w
  by_cases heq : v = w
  · subst heq
    simp
  · by_cases hadj : G.Adj v w
    · simp [SimpleGraph.compl_adj, heq, hadj]
    · simp [SimpleGraph.compl_adj, heq, hadj]

theorem join_eq_compl_sumGraph_compl :
    join G H = (sumGraph (Gᶜ) (Hᶜ))ᶜ := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      rw [join_adj_inl, SimpleGraph.compl_adj, sumGraph_adj_inl, SimpleGraph.compl_adj]
      constructor
      · intro h
        exact ⟨fun he => h.ne (Sum.inl.inj he), fun hc => hc.2 h⟩
      · rintro ⟨hne, hnc⟩
        by_contra hAdj
        exact hnc ⟨fun he => hne (by rw [he]), hAdj⟩
    | inr b =>
      rw [join_adj_inl_inr, SimpleGraph.compl_adj, sumGraph_adj_inl_inr]
      simp
  | inr a =>
    cases y with
    | inl b =>
      rw [join_adj_inr_inl, SimpleGraph.compl_adj, sumGraph_adj_inr_inl]
      simp
    | inr b =>
      rw [join_adj_inr, SimpleGraph.compl_adj, sumGraph_adj_inr, SimpleGraph.compl_adj]
      constructor
      · intro h
        exact ⟨fun he => h.ne (Sum.inr.inj he), fun hc => hc.2 h⟩
      · rintro ⟨hne, hnc⟩
        by_contra hAdj
        exact hnc ⟨fun he => hne (by rw [he]), hAdj⟩

theorem lap_add_lap_compl_mulVec (x : V → ℝ) :
    lap G ℝ *ᵥ x + lap (Gᶜ) ℝ *ᵥ x =
      (Fintype.card V : ℝ) • x - (∑ i, x i) • (1 : V → ℝ) := by
  have h := congrArg (fun M : Matrix V V ℝ => M *ᵥ x) (lap_add_lap_compl G)
  rw [Matrix.add_mulVec] at h
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, allOnes_mulVec]

theorem lap_mulVec_smul_one (c : ℝ) :
    (lap G ℝ) *ᵥ (c • (1 : V → ℝ)) = 0 := by
  rw [Matrix.mulVec_smul, lap_mulVec_one, smul_zero]

theorem ker_lap_eq_span_one_of_connected [Nonempty V] (hc : G.Connected) :
    LinearMap.ker (lap G ℝ).mulVecLin = Submodule.span ℝ ({1} : Set (V → ℝ)) := by
  have hle : Submodule.span ℝ ({1} : Set (V → ℝ)) ≤ LinearMap.ker (lap G ℝ).mulVecLin := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact lap_mulVec_one G
  haveI := hc.nonempty
  have hfr : Module.finrank ℝ ↥(Submodule.span ℝ ({1} : Set (V → ℝ))) =
      Module.finrank ℝ ↥(LinearMap.ker (lap G ℝ).mulVecLin) := by
    rw [finrank_span_singleton (one_ne_zero : (1 : V → ℝ) ≠ 0), finrank_ker_lap,
      (connected_iff_card_connectedComponent_eq_one G).mp hc]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

theorem not_connected_of_hasEigenvalue_compl_card [Nonempty V]
    (h : (lapEigenEnd (Gᶜ)).HasEigenvalue (Fintype.card V : ℝ)) :
    ¬ G.Connected := by
  intro hc
  obtain ⟨x, hxmem, hxne⟩ := h.exists_hasEigenvector
  have hxeq : (lap (Gᶜ) ℝ) *ᵥ x = (Fintype.card V : ℝ) • x := by
    have h' := (show (lapEigenEnd (Gᶜ)).HasEigenvector (Fintype.card V : ℝ) x from ⟨hxmem, hxne⟩).apply_eq_smul
    rwa [Matrix.mulVecLin_apply] at h'
  have hid := lap_add_lap_compl_mulVec G x
  rw [hxeq] at hid
  have hLGx : (lap G ℝ) *ᵥ x = -((∑ i, x i)) • (1 : V → ℝ) := by
    have h2 : (lap G ℝ) *ᵥ x + (Fintype.card V : ℝ) • x =
        (-((∑ i, x i)) • (1 : V → ℝ)) + (Fintype.card V : ℝ) • x := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hid
    exact add_right_cancel h2
  have hsum : ∑ i, x i = 0 := by
    have h1 := lap_sum_mulVec_apply G x
    rw [hLGx] at h1
    have h2 : ∑ i, (-((∑ i, x i)) • (1 : V → ℝ)) i
        = -((∑ i, x i) * (Fintype.card V : ℝ)) := by
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    rw [h2] at h1
    have hn : (Fintype.card V : ℝ) ≠ 0 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      exact_mod_cast hpos.ne'
    have := neg_eq_zero.mp h1
    exact (mul_eq_zero.mp this).resolve_right hn
  have hLGx0 : (lap G ℝ) *ᵥ x = 0 := by
    rw [hLGx, hsum]
    simp
  have hxker : x ∈ LinearMap.ker (lap G ℝ).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hLGx0
  have hxspan : x ∈ Submodule.span ℝ ({1} : Set (V → ℝ)) := by
    rw [← ker_lap_eq_span_one_of_connected G hc]
    exact hxker
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hxspan
  have hsum_c : ∑ i, x i = c * (Fintype.card V : ℝ) := by
    rw [← hc']
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hc0 : c = 0 := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      exact_mod_cast hpos.ne'
    rw [hsum_c] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hn
  apply hxne
  rw [← hc', hc0, zero_smul]

theorem hasEigenvalue_compl_card_of_not_connected [Nonempty V] (hnc : ¬ G.Connected) :
    (lapEigenEnd (Gᶜ)).HasEigenvalue (Fintype.card V : ℝ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  
  have hker_le : Submodule.span ℝ ({1} : Set (V → ℝ)) ≤ LinearMap.ker (lap G ℝ).mulVecLin := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact lap_mulVec_one G
  have hnotle : ¬ LinearMap.ker (lap G ℝ).mulVecLin ≤
      Submodule.span ℝ ({1} : Set (V → ℝ)) := by
    intro hle
    have h1 : Module.finrank ℝ ↥(LinearMap.ker (lap G ℝ).mulVecLin) ≤
        Module.finrank ℝ ↥(Submodule.span ℝ ({1} : Set (V → ℝ))) :=
      Submodule.finrank_mono hle
    rw [finrank_ker_lap, finrank_span_singleton (one_ne_zero : (1 : V → ℝ) ≠ 0)] at h1
    have h2 : 2 ≤ Fintype.card G.ConnectedComponent :=
      (not_connected_iff_two_le_card_connectedComponent G).mp hnc
    omega
  obtain ⟨v, hvker, hvspan⟩ := Set.not_subset.mp (show ¬ ((LinearMap.ker (lap G ℝ).mulVecLin : Set (V → ℝ)) ⊆
    (Submodule.span ℝ ({1} : Set (V → ℝ)) : Set (V → ℝ))) from hnotle)
  have hvker' : (lap G ℝ) *ᵥ v = 0 := by
    have h : (lap G ℝ).mulVecLin v = 0 := hvker
    rwa [Matrix.mulVecLin_apply] at h
  
  set c : ℝ := (∑ i, v i) / (Fintype.card V : ℝ) with hc_def
  set x : V → ℝ := v - c • (1 : V → ℝ) with hx_def
  have hxne : x ≠ 0 := by
    intro hx0
    apply hvspan
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    exact (sub_eq_zero.mp hx0).symm
  have hxLG : (lap G ℝ) *ᵥ x = 0 := by
    rw [hx_def]
    rw [Matrix.mulVec_sub, hvker', lap_mulVec_smul_one, sub_zero]
  have hxsum : ∑ i, x i = 0 := by
    have h1 : ∑ i, x i = (∑ i, v i) - c * (Fintype.card V : ℝ) := by
      rw [hx_def]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [h1, hc_def]
    field_simp
    ring
  have hid := lap_add_lap_compl_mulVec G x
  rw [hxLG, hxsum] at hid
  have hxeq : (lap (Gᶜ) ℝ) *ᵥ x = (Fintype.card V : ℝ) • x := by
    simpa using hid
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hxne⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact hxeq

theorem hasEigenvalue_compl_card_iff_not_connected [Nonempty V] :
    (lapEigenEnd (Gᶜ)).HasEigenvalue (Fintype.card V : ℝ) ↔ ¬ G.Connected :=
  ⟨not_connected_of_hasEigenvalue_compl_card G,
    hasEigenvalue_compl_card_of_not_connected G⟩

theorem degree_eq_of_adj_iff {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) (v : V) :
    G₁.degree v = G₂.degree v := by
  apply Nat.cast_injective (R := ℝ)
  rw [SimpleGraph.degree_eq_sum_if_adj (G := G₁) (R := ℝ) v,
    SimpleGraph.degree_eq_sum_if_adj (G := G₂) (R := ℝ) v]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : G₁.Adj v w
  · rw [if_pos hw, if_pos ((h v w).mp hw)]
  · rw [if_neg hw, if_neg (fun h2 => hw ((h v w).mpr h2))]

theorem lap_eq_of_adj_iff {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : ∀ a b, G₁.Adj a b ↔ G₂.Adj a b) : lap G₁ ℝ = lap G₂ ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [lap_diag, lap_diag, degree_eq_of_adj_iff h i]
  · rw [lap_offdiag G₁ hij, lap_offdiag G₂ hij]
    by_cases hadj : G₁.Adj i j
    · rw [if_pos hadj, if_pos ((h i j).mp hadj)]
    · rw [if_neg hadj, if_neg (fun h2 => hadj ((h i j).mpr h2))]

theorem join_adj_iff_compl_sumGraph (p q : V ⊕ W) :
    (join G H).Adj p q ↔ ((sumGraph (Gᶜ) (Hᶜ))ᶜ).Adj p q := by
  rw [join_eq_compl_sumGraph_compl]

theorem hasEigenvalue_join_iff [Nonempty V] [Nonempty W] (t : ℝ) :
    (endJoin G H).HasEigenvalue t ↔
      t = 0 ∨
      t = ((Fintype.card V : ℝ) + (Fintype.card W : ℝ)) ∨
      (∃ s : ℝ, (endG G).HasEigenvalue s ∧ t = (Fintype.card W : ℝ) + s ∧
        (s ≠ 0 ∨ ¬ G.Connected)) ∨
      (∃ u : ℝ, (endH H).HasEigenvalue u ∧ t = (Fintype.card V : ℝ) + u ∧
        (u ≠ 0 ∨ ¬ H.Connected)) := by
  classical
  have hN : (Fintype.card (V ⊕ W) : ℝ)
      = (Fintype.card V : ℝ) + (Fintype.card W : ℝ) := by
    rw [Fintype.card_sum]; push_cast; ring
  have hlap : lap (join G H) ℝ = lap ((sumGraph (Gᶜ) (Hᶜ))ᶜ) ℝ :=
    lap_eq_of_adj_iff (fun p q => join_adj_iff_compl_sumGraph G H p q)
  have hcompl_eq : lapComplEnd (sumGraph (Gᶜ) (Hᶜ)) = endJoin G H := by
    unfold lapComplEnd endJoin
    rw [← hlap]
  constructor
  · intro ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    by_cases htN : t = ((Fintype.card V : ℝ) + (Fintype.card W : ℝ))
    · exact Or.inr (Or.inl htN)
    right; right
    have hs0 : ((Fintype.card (V ⊕ W) : ℝ) - t) ≠ 0 := by
      intro h
      apply htN
      rw [← hN]
      linarith
    have hS : (lapEigenEnd (sumGraph (Gᶜ) (Hᶜ))).HasEigenvalue
        ((Fintype.card (V ⊕ W) : ℝ) - t) := by
      have key := (hasEigenvalue_compl_iff (sumGraph (Gᶜ) (Hᶜ)) (t := t) ht0 hs0)
      rw [hcompl_eq] at key
      exact key.mp ht
    rcases (hasEigenvalue_sum_iff (G := Gᶜ) (H := Hᶜ)
      ((Fintype.card (V ⊕ W) : ℝ) - t)).mp hS with hG' | hH'
    · have hG'' : (lapEigenEnd (Gᶜ)).HasEigenvalue ((Fintype.card (V ⊕ W) : ℝ) - t) := by
        simpa [endG, lapEigenEnd] using hG'
      by_cases hzero : (Fintype.card V : ℝ) - ((Fintype.card (V ⊕ W) : ℝ) - t) = 0
      · have hs0eq : ((Fintype.card (V ⊕ W) : ℝ) - t) = (Fintype.card V : ℝ) := by
          linarith
        have hnc : ¬ G.Connected :=
          (hasEigenvalue_compl_card_iff_not_connected G).mp (by rwa [hs0eq] at hG'')
        have ht_eq : t = (Fintype.card W : ℝ) + 0 := by
          linarith [hN, hs0eq]
        exact Or.inl ⟨0, hasEigenvalue_lap_zero G, ht_eq, Or.inr hnc⟩
      · have hG_eig : (lapEigenEnd G).HasEigenvalue
            ((Fintype.card V : ℝ) - ((Fintype.card (V ⊕ W) : ℝ) - t)) :=
          (hasEigenvalue_compl_iff G (t := ((Fintype.card (V ⊕ W) : ℝ) - t)) hs0 hzero).mp hG''
        have ht_eq : t = (Fintype.card W : ℝ) +
            ((Fintype.card V : ℝ) - ((Fintype.card (V ⊕ W) : ℝ) - t)) := by
          linarith [hN]
        exact Or.inl ⟨_, by simpa [endG, lapEigenEnd] using hG_eig, ht_eq, Or.inl hzero⟩
    · have hH'' : (lapEigenEnd (Hᶜ)).HasEigenvalue ((Fintype.card (V ⊕ W) : ℝ) - t) := by
        simpa [endH, lapEigenEnd] using hH'
      by_cases hzero : (Fintype.card W : ℝ) - ((Fintype.card (V ⊕ W) : ℝ) - t) = 0
      · have hs0eq : ((Fintype.card (V ⊕ W) : ℝ) - t) = (Fintype.card W : ℝ) := by
          linarith
        have hnc : ¬ H.Connected :=
          (hasEigenvalue_compl_card_iff_not_connected H).mp (by rwa [hs0eq] at hH'')
        have ht_eq : t = (Fintype.card V : ℝ) + 0 := by
          linarith [hN, hs0eq]
        exact Or.inr ⟨0, hasEigenvalue_lap_zero H, ht_eq, Or.inr hnc⟩
      · have hH_eig : (lapEigenEnd H).HasEigenvalue
            ((Fintype.card W : ℝ) - ((Fintype.card (V ⊕ W) : ℝ) - t)) :=
          (hasEigenvalue_compl_iff H (t := ((Fintype.card (V ⊕ W) : ℝ) - t)) hs0 hzero).mp hH''
        have ht_eq : t = (Fintype.card V : ℝ) +
            ((Fintype.card W : ℝ) - ((Fintype.card (V ⊕ W) : ℝ) - t)) := by
          linarith [hN]
        exact Or.inr ⟨_, by simpa [endH, lapEigenEnd] using hH_eig, ht_eq, Or.inl hzero⟩
  · intro h
    rcases h with ht0 | htN | hrest
    · rw [ht0]; exact hasEigenvalue_join_zero G H
    · rw [htN]; exact hasEigenvalue_join_top G H
    · rcases hrest with ⟨s, hs, hts, hs0⟩ | ⟨u, hu, htu, hu0⟩
      · by_cases hs0' : s = 0
        · have hnc : ¬ G.Connected := by
            rcases hs0 with hsne | hnc
            · exact absurd hs0' hsne
            · exact hnc
          have ht_eq : t = (Fintype.card W : ℝ) := by
            rw [hts, hs0']; ring
          have ht0' : t ≠ 0 := by
            rw [ht_eq]
            have hpos : 0 < Fintype.card W := Fintype.card_pos
            exact_mod_cast hpos.ne'
          have hNt : ((Fintype.card (V ⊕ W) : ℝ) - t) = (Fintype.card V : ℝ) := by
            rw [ht_eq, hN]; ring
          have hNt0 : ((Fintype.card (V ⊕ W) : ℝ) - t) ≠ 0 := by
            rw [hNt]
            have hpos : 0 < Fintype.card V := Fintype.card_pos
            exact_mod_cast hpos.ne'
          have hGc : (lapEigenEnd (Gᶜ)).HasEigenvalue (Fintype.card V : ℝ) :=
            (hasEigenvalue_compl_card_iff_not_connected G).mpr hnc
          have hSum : (lapEigenEnd (sumGraph (Gᶜ) (Hᶜ))).HasEigenvalue
              (Fintype.card V : ℝ) :=
            (hasEigenvalue_sum_iff (G := Gᶜ) (H := Hᶜ) (Fintype.card V : ℝ)).mpr
              (Or.inl (by simpa [endG, lapEigenEnd] using hGc))
          have key := (hasEigenvalue_compl_iff (sumGraph (Gᶜ) (Hᶜ)) (t := t) ht0' hNt0).mpr (by
            rwa [hNt])
          rw [hcompl_eq] at key
          exact key
        · have hj := hasEigenvalue_join_of_hasEigenvalue G H hs hs0'
          rwa [← hts] at hj
      · by_cases hu0' : u = 0
        · have hnc : ¬ H.Connected := by
            rcases hu0 with hune | hnc
            · exact absurd hu0' hune
            · exact hnc
          have ht_eq : t = (Fintype.card V : ℝ) := by
            rw [htu, hu0']; ring
          have ht0' : t ≠ 0 := by
            rw [ht_eq]
            have hpos : 0 < Fintype.card V := Fintype.card_pos
            exact_mod_cast hpos.ne'
          have hNt : ((Fintype.card (V ⊕ W) : ℝ) - t) = (Fintype.card W : ℝ) := by
            rw [ht_eq, hN]; ring
          have hNt0 : ((Fintype.card (V ⊕ W) : ℝ) - t) ≠ 0 := by
            rw [hNt]
            have hpos : 0 < Fintype.card W := Fintype.card_pos
            exact_mod_cast hpos.ne'
          have hHc : (lapEigenEnd (Hᶜ)).HasEigenvalue (Fintype.card W : ℝ) :=
            (hasEigenvalue_compl_card_iff_not_connected H).mpr hnc
          have hSum : (lapEigenEnd (sumGraph (Gᶜ) (Hᶜ))).HasEigenvalue
              (Fintype.card W : ℝ) :=
            (hasEigenvalue_sum_iff (G := Gᶜ) (H := Hᶜ) (Fintype.card W : ℝ)).mpr
              (Or.inr (by simpa [endH, lapEigenEnd] using hHc))
          have key := (hasEigenvalue_compl_iff (sumGraph (Gᶜ) (Hᶜ)) (t := t) ht0' hNt0).mpr (by
            rwa [hNt])
          rw [hcompl_eq] at key
          exact key
        · have hj := hasEigenvalue_join_of_hasEigenvalue_right G H hu hu0'
          rwa [← htu] at hj

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

noncomputable instance : DecidableRel (cartesianProduct G H).Adj := Classical.decRel _

theorem cartesianProduct_adj_iff (p q : V × W) :
    (cartesianProduct G H).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2) :=
  Iff.rfl

theorem cartesianProduct_degree (p : V × W) :
    (cartesianProduct G H).degree p = G.degree p.1 + H.degree p.2 := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [SimpleGraph.degree_eq_sum_if_adj, Fintype.sum_prod_type]
  have hpt : ∀ a b, (if (cartesianProduct G H).Adj p (a, b) then (1 : ℝ) else 0) =
      ((if p.1 = a then (if H.Adj p.2 b then (1 : ℝ) else 0) else 0) +
        (if p.2 = b then (if G.Adj p.1 a then (1 : ℝ) else 0) else 0)) := by
    intro a b
    by_cases h1 : p.1 = a <;> by_cases h2 : p.2 = b <;>
      simp [cartesianProduct, h1, h2]
  simp_rw [hpt]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ a : V, ∑ b : W,
      (if p.1 = a then (if H.Adj p.2 b then (1 : ℝ) else 0) else 0)) = (H.degree p.2 : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ b : W,
        (∑ a : V, (if p.1 = a then (if H.Adj p.2 b then (1 : ℝ) else 0) else 0)) =
          (if H.Adj p.2 b then (1 : ℝ) else 0) := by
      intro b
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [hinner]
    rw [show (∑ b : W, (if H.Adj p.2 b then (1 : ℝ) else 0)) = (H.degree p.2 : ℝ) from
      (SimpleGraph.degree_eq_sum_if_adj H p.2).symm]
  have h2 : (∑ a : V, ∑ b : W,
      (if p.2 = b then (if G.Adj p.1 a then (1 : ℝ) else 0) else 0)) = (G.degree p.1 : ℝ) := by
    have hinner : ∀ a : V,
        (∑ b : W, (if p.2 = b then (if G.Adj p.1 a then (1 : ℝ) else 0) else 0)) =
          (if G.Adj p.1 a then (1 : ℝ) else 0) := by
      intro a
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [hinner]
    rw [show (∑ a : V, (if G.Adj p.1 a then (1 : ℝ) else 0)) = (G.degree p.1 : ℝ) from
      (SimpleGraph.degree_eq_sum_if_adj G p.1).symm]
  rw [h1, h2, add_comm]

theorem cartesianProduct_lap_diag (p : V × W) :
    lap (cartesianProduct G H) ℝ p p = (G.degree p.1 : ℝ) + (H.degree p.2 : ℝ) := by
  rw [lap_diag, cartesianProduct_degree]
  push_cast
  ring

theorem cartesianProduct_lap_offdiag {p q : V × W} (hpq : p ≠ q) :
    lap (cartesianProduct G H) ℝ p q =
      (if (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
        then (-1 : ℝ) else 0) := by
  rw [lap_offdiag _ hpq]
  by_cases h : (cartesianProduct G H).Adj p q
  · rw [if_pos h, if_pos ((cartesianProduct_adj_iff G H p q).mp h)]
  · rw [if_neg h, if_neg (fun hq => h ((cartesianProduct_adj_iff G H p q).mpr hq))]

theorem cartesianProduct_lap_kronecker :
    lap (cartesianProduct G H) ℝ =
      Matrix.kroneckerMap (· * ·) (lap G ℝ) (1 : Matrix W W ℝ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) (lap H ℝ) := by
  ext p q
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2 = q.2
    · 
      have hpq : p = q := Prod.ext h1 h2
      subst hpq
      rw [cartesianProduct_lap_diag, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
      simp
    · 
      have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
      rw [cartesianProduct_lap_offdiag G H hpq, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.one_apply]
      rw [if_neg h2, if_pos h1]
      simp only [mul_zero, zero_add, one_mul]
      rw [lap_offdiag H h2]
      by_cases hh : H.Adj p.2 q.2
      · rw [if_pos (Or.inl ⟨h1, hh⟩), if_pos hh] <;> ring
      · rw [if_neg (by rintro (⟨-, h⟩ | ⟨-, h'⟩); exact hh h; exact h2 h'), if_neg hh] <;> ring
  · by_cases h2 : p.2 = q.2
    · 
      have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      rw [cartesianProduct_lap_offdiag G H hpq, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.one_apply]
      rw [if_pos h2, if_neg h1]
      simp only [mul_one, mul_zero, add_zero]
      rw [lap_offdiag G h1]
      by_cases hh : G.Adj p.1 q.1
      · rw [if_pos (Or.inr ⟨hh, h2⟩), if_pos hh] <;> ring
      · rw [if_neg (by rintro (⟨h', -⟩ | ⟨h, -⟩); exact h1 h'; exact hh h), if_neg hh] <;> ring
    · 
      have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      rw [cartesianProduct_lap_offdiag G H hpq, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.one_apply]
      rw [if_neg h2, if_neg h1]
      simp only [mul_zero, add_zero]
      have hcond : ¬(((p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2))) := by
        rintro (⟨h', -⟩ | ⟨-, h'⟩)
        · exact h1 h'
        · exact h2 h'
      rw [if_neg hcond]
      ring

theorem kronecker_diagonal_add (dG : V → ℝ) (dH : W → ℝ) :
    Matrix.kroneckerMap (· * ·) (Matrix.diagonal dG) (1 : Matrix W W ℝ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) (Matrix.diagonal dH) =
      Matrix.diagonal (fun p : V × W => dG p.1 + dH p.2) := by
  ext p q
  rw [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    subst hpq
    simp
  · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
    rw [if_neg hpq]
    simp [h1, h2]
  · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    rw [if_neg hpq]
    simp [h1, h2]
  · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
    rw [if_neg hpq]
    simp [h1, h2]

theorem charpoly_kronecker_diagonal_add (dG : V → ℝ) (dH : W → ℝ) :
    (Matrix.kroneckerMap (· * ·) (Matrix.diagonal dG) (1 : Matrix W W ℝ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) (Matrix.diagonal dH)).charpoly =
      ∏ p : V × W, (Polynomial.X - Polynomial.C (dG p.1 + dH p.2)) := by
  rw [kronecker_diagonal_add, Matrix.charpoly_diagonal]

theorem charpoly_kronecker_lap_eigenvalues :
    (Matrix.kroneckerMap (· * ·)
        (Matrix.diagonal (fun a => (lap_isHermitian G).eigenvalues a)) (1 : Matrix W W ℝ) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ)
        (Matrix.diagonal (fun b => (lap_isHermitian H).eigenvalues b))).charpoly =
      ∏ p : V × W,
        (Polynomial.X - Polynomial.C
          ((lap_isHermitian G).eigenvalues p.1 + (lap_isHermitian H).eigenvalues p.2)) :=
  charpoly_kronecker_diagonal_add
    (fun a => (lap_isHermitian G).eigenvalues a)
    (fun b => (lap_isHermitian H).eigenvalues b)

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev lapEnd : Module.End ℝ (V → ℝ) := Matrix.mulVecLin (lap G ℝ)

theorem eigenspace_zero_eq_ker :
    (lapEnd G).eigenspace 0 = LinearMap.ker (lapEnd G) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, zero_smul]

theorem finrank_eigenspace_zero :
    Module.finrank ℝ ((lapEnd G).eigenspace 0) = Fintype.card G.ConnectedComponent := by
  rw [eigenspace_zero_eq_ker]
  exact finrank_ker_lap G

theorem card_zero_eigenvalues [Nonempty V] :
    Fintype.card {i : V // (lap_isHermitian G).eigenvalues i = 0} =
      Fintype.card G.ConnectedComponent := by
  have hrank := (lap_isHermitian G).rank_eq_card_non_zero_eigs
  have hrn := LinearMap.finrank_range_add_finrank_ker ((lap G ℝ).mulVecLin)
  rw [finrank_ker_lap G, Module.finrank_fintype_fun_eq_card] at hrn
  have hrank' : (lap G ℝ).rank + Fintype.card G.ConnectedComponent = Fintype.card V := by
    simpa [Matrix.rank] using hrn
  have hpart : Fintype.card {i : V // (lap_isHermitian G).eigenvalues i = 0} +
      Fintype.card {i : V // (lap_isHermitian G).eigenvalues i ≠ 0} = Fintype.card V := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [show Finset.filter (fun i => (lap_isHermitian G).eigenvalues i ≠ 0) Finset.univ
        = Finset.filter (fun i => ¬((lap_isHermitian G).eigenvalues i = 0)) Finset.univ
        from rfl]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => (lap_isHermitian G).eigenvalues i = 0)
    rwa [Finset.card_univ] at h
  omega

theorem exists_zero_eigenvalue [Nonempty V] :
    ∃ i : V, (lap_isHermitian G).eigenvalues i = 0 := by
  have hdet : (lap G ℝ).det = ∏ i, (lap_isHermitian G).eigenvalues i :=
    (lap_isHermitian G).det_eq_prod_eigenvalues
  have h0 : (lap G ℝ).det = 0 := lap_det_eq_zero G
  rw [hdet] at h0
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
  exact ⟨i, hi⟩

theorem eigenvalues₀_last_eq_zero [Nonempty V] :
    (lap_isHermitian G).eigenvalues₀
      ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩ = 0 := by
  obtain ⟨i, hi⟩ := exists_zero_eigenvalue G
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hzero : (lap_isHermitian G).eigenvalues₀ (e.symm i) = 0 := by
    rw [← hi]
    simp [Matrix.IsHermitian.eigenvalues, e]
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩
  have hlefin : e.symm i ≤ lastIdx := by
    rw [Fin.le_def]
    show (e.symm i).val ≤ Fintype.card V - 1
    have := (e.symm i).isLt
    omega
  have hle := (lap_isHermitian G).eigenvalues₀_antitone hlefin
  change (lap_isHermitian G).eigenvalues₀ lastIdx = 0
  rw [hzero] at hle
  have hnn := lap_eigenvalues₀_nonneg G lastIdx
  linarith

noncomputable def algConnectivity : ℝ :=
  if h : 2 ≤ Fintype.card V then
    (lap_isHermitian G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def twinVec (u w : V) : V → ℝ :=
  fun z => (if z = u then (1 : ℝ) else 0) - (if z = w then (1 : ℝ) else 0)

theorem twinVec_apply (u w z : V) :
    twinVec u w z = (if z = u then (1 : ℝ) else 0) - (if z = w then (1 : ℝ) else 0) :=
  rfl

theorem twin_not_adj {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) : ¬ G.Adj u w :=
  fun huw => (G.loopless.irrefl w) ((h w).mp huw)

theorem twin_degree_eq {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) :
    G.degree u = G.degree w := by
  have hneigh : G.neighborFinset u = G.neighborFinset w := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact h z
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree, hneigh]

theorem lap_mulVec_twinVec {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) :
    (lap G ℝ) *ᵥ twinVec u w = (G.degree u : ℝ) • twinVec u w := by
  have hnonadj : ¬ G.Adj u w := twin_not_adj G h
  have hdeg : G.degree u = G.degree w := twin_degree_eq G h
  ext v
  change (G.lapMatrix ℝ *ᵥ twinVec u w) v = (G.degree u : ℝ) * twinVec u w v
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  by_cases hvu : v = u
  · rw [hvu]
    have hsum0 : ∑ y ∈ G.neighborFinset u, twinVec u w y = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hadj : G.Adj u y := by simpa [SimpleGraph.mem_neighborFinset] using hy
      have hyu : y ≠ u := (SimpleGraph.Adj.ne hadj).symm
      have hyw : y ≠ w := fun h' => hnonadj (h' ▸ hadj)
      simp [twinVec, hyu, hyw]
    rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul, hsum0, sub_zero]
  · by_cases hvw : v = w
    · rw [hvw]
      have hsum0 : ∑ y ∈ G.neighborFinset w, twinVec u w y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hadj : G.Adj w y := by simpa [SimpleGraph.mem_neighborFinset] using hy
        have hyw : y ≠ w := (SimpleGraph.Adj.ne hadj).symm
        have hyu : y ≠ u := fun h' => hnonadj ((G.adj_comm u w).mpr (h' ▸ hadj))
        simp [twinVec, hyw, hyu]
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        nsmul_eq_mul, hsum0, sub_zero]
      simp [twinVec, hdeg]
    · have hsum0 : ∑ y ∈ G.neighborFinset v, twinVec u w y = 0 := by
        simp only [twinVec, Finset.sum_sub_distrib]
        have h1 : ∑ y ∈ G.neighborFinset v, (if y = u then (1 : ℝ) else 0) =
            if u ∈ G.neighborFinset v then 1 else 0 := by
          rw [Finset.sum_ite_eq']
        have h2 : ∑ y ∈ G.neighborFinset v, (if y = w then (1 : ℝ) else 0) =
            if w ∈ G.neighborFinset v then 1 else 0 := by
          rw [Finset.sum_ite_eq']
        rw [h1, h2]
        have hiff : (u ∈ G.neighborFinset v) ↔ (w ∈ G.neighborFinset v) := by
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨fun hu => (G.adj_comm v w).mpr ((h v).mp ((G.adj_comm u v).mpr hu)),
            fun hw => (G.adj_comm u v).mp ((h v).mpr ((G.adj_comm v w).mp hw))⟩
        by_cases huv : u ∈ G.neighborFinset v
        · rw [if_pos huv, if_pos (hiff.mp huv)]; ring
        · rw [if_neg huv, if_neg (fun hh => huv (hiff.mpr hh))]; ring
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        nsmul_eq_mul, hsum0, sub_zero]
      simp [twinVec, hvu, hvw]

theorem hasEigenvalue_twin {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) (hne : u ≠ w) :
    (lapEigenEnd G).HasEigenvalue (G.degree u : ℝ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := twinVec u w) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact lap_mulVec_twinVec G h
  · intro hv
    have h1 := congrFun hv u
    have h2 := congrFun hv w
    simp [twinVec, hne] at h1 h2

noncomputable abbrev matEnd (L : Matrix V V ℝ) : Module.End ℝ (V → ℝ) := Matrix.mulVecLin L

theorem hasEigenvalue_rankOne_update (L : Matrix V V ℝ) (v : V → ℝ) (d : ℝ)
    (hLv : L *ᵥ v = d • v) (hvv : v ⬝ᵥ v = 2) :
    (matEnd (L + Matrix.vecMulVec v v)).HasEigenvalue (d + 2) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, matEnd, Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [hLv, Matrix.vecMulVec_mulVec, hvv]
    simp only [add_smul]
    ext i
    simp [Pi.smul_apply, mul_comm]
  · intro hv
    rw [hv] at hvv
    simp at hvv

theorem twinVec_dot_self {u w : V} (hne : u ≠ w) :
    twinVec u w ⬝ᵥ twinVec u w = 2 := by
  have hpt : ∀ z : V, twinVec u w z * twinVec u w z =
      (if z = u then (1 : ℝ) else 0) + (if z = w then (1 : ℝ) else 0) := by
    intro z
    by_cases hzu : z = u
    · subst hzu; simp [twinVec, hne]
    · by_cases hzw : z = w
      · subst hzw; simp [twinVec, hzu]
      · simp [twinVec, hzu, hzw]
  rw [dotProduct]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

theorem hasEigenvalue_twin_add_rankOne {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z)
    (hne : u ≠ w) :
    (matEnd (lap G ℝ + Matrix.vecMulVec (twinVec u w) (twinVec u w))).HasEigenvalue
      ((G.degree u : ℝ) + 2) :=
  hasEigenvalue_rankOne_update (lap G ℝ) (twinVec u w) (G.degree u : ℝ)
    (lap_mulVec_twinVec G h) (twinVec_dot_self hne)

theorem add_rankOne_mulVec (L : Matrix V V ℝ) (v z : V → ℝ) :
    (L + Matrix.vecMulVec v v) *ᵥ z = L *ᵥ z + (v ⬝ᵥ z) • v := by
  rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
  congr 1
  ext i
  simp [Pi.smul_apply, mul_comm]

theorem eigenspace_add_rankOne_le (L : Matrix V V ℝ) (v : V → ℝ) (d lam : ℝ)
    (hL : Lᵀ = L) (hLv : L *ᵥ v = d • v) (hvv : v ⬝ᵥ v = 2) (hlam : lam ≠ d + 2)
    {z : V → ℝ}
    (hz : z ∈ (matEnd (L + Matrix.vecMulVec v v)).eigenspace lam) :
    z ∈ (matEnd L).eigenspace lam ∧ v ⬝ᵥ z = 0 := by
  have hz' : (L + Matrix.vecMulVec v v) *ᵥ z = lam • z := by
    have h := hz
    rw [Module.End.mem_eigenspace_iff, matEnd, Matrix.mulVecLin_apply] at h
    exact h
  have hzL : L *ᵥ z + (v ⬝ᵥ z) • v = lam • z := by
    rw [← add_rankOne_mulVec L v z, hz']
  
  have hsym : v ⬝ᵥ (L *ᵥ z) = d * (v ⬝ᵥ z) := by
    rw [← Matrix.dotProduct_transpose_mulVec L z v, hL, hLv]
    simp only [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hdot : v ⬝ᵥ (L *ᵥ z) + (v ⬝ᵥ z) * (v ⬝ᵥ v) = lam * (v ⬝ᵥ z) := by
    have := congrArg (fun w => v ⬝ᵥ w) hzL
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm] using this
  rw [hsym, hvv] at hdot
  have hdistinct : (d + 2 - lam) * (v ⬝ᵥ z) = 0 := by
    have hd : (d + 2 - lam) * (v ⬝ᵥ z) =
        d * (v ⬝ᵥ z) + (v ⬝ᵥ z) * 2 - lam * (v ⬝ᵥ z) := by ring
    rw [hd]
    linarith
  have hprod : v ⬝ᵥ z = 0 := by
    rcases mul_eq_zero.mp hdistinct with h | h
    · exact absurd (by linarith : lam = d + 2) hlam
    · exact h
  constructor
  · rw [Module.End.mem_eigenspace_iff, matEnd, Matrix.mulVecLin_apply]
    rw [hprod] at hzL
    simpa using hzL
  · exact hprod

theorem eigenspace_add_rankOne_ge (L : Matrix V V ℝ) (v : V → ℝ) (lam : ℝ) {z : V → ℝ}
    (hz : z ∈ (matEnd L).eigenspace lam) (hvz : v ⬝ᵥ z = 0) :
    z ∈ (matEnd (L + Matrix.vecMulVec v v)).eigenspace lam := by
  have hz' : L *ᵥ z = lam • z := by
    have h := hz
    rw [Module.End.mem_eigenspace_iff, matEnd, Matrix.mulVecLin_apply] at h
    exact h
  rw [Module.End.mem_eigenspace_iff, matEnd, Matrix.mulVecLin_apply,
    add_rankOne_mulVec, hz', hvz]
  simp

noncomputable def dotLinear (v : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun z => v ⬝ᵥ z
  map_add' := by intro x y; simp [dotProduct_add]
  map_smul' := by intro c x; simp [dotProduct_smul, smul_eq_mul]

theorem eigenspace_add_rankOne_eq (L : Matrix V V ℝ) (v : V → ℝ) (d lam : ℝ)
    (hL : Lᵀ = L) (hLv : L *ᵥ v = d • v) (hvv : v ⬝ᵥ v = 2) (hlam : lam ≠ d + 2) :
    (matEnd (L + Matrix.vecMulVec v v)).eigenspace lam =
      (matEnd L).eigenspace lam ⊓ LinearMap.ker (dotLinear v) := by
  ext z
  constructor
  · intro hz
    obtain ⟨h1, h2⟩ := eigenspace_add_rankOne_le L v d lam hL hLv hvv hlam hz
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact eigenspace_add_rankOne_ge L v lam h1 h2

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def addEdge (u w : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (u ≠ w ∧ ((a = u ∧ b = w) ∨ (a = w ∧ b = u)))
  symm := ⟨fun a b h => by
    rcases h with h | ⟨hne, h | h⟩
    · exact Or.inl (G.symm.symm a b h)
    · exact Or.inr ⟨hne, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨hne, h | h⟩
    · exact G.loopless.irrefl a h
    · exact hne (h.1.symm.trans h.2)
    · exact hne (h.2.symm.trans h.1)⟩

noncomputable instance : DecidableRel (addEdge G u w).Adj := Classical.decRel _

theorem addEdge_adj {u w a b : V} :
    (addEdge G u w).Adj a b ↔
      G.Adj a b ∨ (u ≠ w ∧ ((a = u ∧ b = w) ∨ (a = w ∧ b = u))) :=
  Iff.rfl

theorem addEdge_neighborFinset_left {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) (hne : u ≠ w) :
    (addEdge G u w).neighborFinset u = insert w (G.neighborFinset u) := by
  ext b
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, addEdge_adj]
  constructor
  · rintro (h1 | ⟨-, h2 | h2⟩)
    · exact Or.inr h1
    · exact Or.inl h2.2
    · exact absurd h2.1 hne
  · rintro (rfl | h1)
    · exact Or.inr ⟨hne, Or.inl ⟨trivial, rfl⟩⟩
    · exact Or.inl h1

theorem addEdge_neighborFinset_right {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) (hne : u ≠ w) :
    (addEdge G u w).neighborFinset w = insert u (G.neighborFinset w) := by
  ext b
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, addEdge_adj]
  constructor
  · rintro (h1 | ⟨-, h2 | h2⟩)
    · exact Or.inr h1
    · exact absurd h2.1 (fun h => hne h.symm)
    · exact Or.inl h2.2
  · rintro (rfl | h1)
    · exact Or.inr ⟨hne, Or.inr ⟨trivial, rfl⟩⟩
    · exact Or.inl h1

theorem addEdge_neighborFinset_other {u w a : V} (hau : a ≠ u) (haw : a ≠ w) :
    (addEdge G u w).neighborFinset a = G.neighborFinset a := by
  ext b
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, addEdge_adj]
  constructor
  · rintro (h1 | ⟨-, h2 | h2⟩)
    · exact h1
    · exact absurd h2.1 hau
    · exact absurd h2.1 haw
  · exact Or.inl

theorem sum_neighborFinset_twinVec {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z) (a : V) :
    ∑ b ∈ G.neighborFinset a, twinVec u w b = 0 := by
  have hnonadj : ¬ G.Adj u w := twin_not_adj G h
  by_cases hau : a = u
  · subst hau
    apply Finset.sum_eq_zero
    intro b hb
    have hadj : G.Adj a b := by simpa [SimpleGraph.mem_neighborFinset] using hb
    have hba : b ≠ a := (SimpleGraph.Adj.ne hadj).symm
    have hbw : b ≠ w := fun h' => hnonadj (h' ▸ hadj)
    simp [twinVec, hba, hbw]
  · by_cases haw : a = w
    · subst haw
      apply Finset.sum_eq_zero
      intro b hb
      have hadj : G.Adj a b := by simpa [SimpleGraph.mem_neighborFinset] using hb
      have hba : b ≠ a := (SimpleGraph.Adj.ne hadj).symm
      have hbu : b ≠ u := fun h' => hnonadj ((G.adj_comm u a).mpr (h' ▸ hadj))
      simp [twinVec, hba, hbu]
    · simp only [twinVec, Finset.sum_sub_distrib]
      have h1 : ∑ b ∈ G.neighborFinset a, (if b = u then (1 : ℝ) else 0) =
          if u ∈ G.neighborFinset a then 1 else 0 := by rw [Finset.sum_ite_eq']
      have h2 : ∑ b ∈ G.neighborFinset a, (if b = w then (1 : ℝ) else 0) =
          if w ∈ G.neighborFinset a then 1 else 0 := by rw [Finset.sum_ite_eq']
      rw [h1, h2]
      have hiff : (u ∈ G.neighborFinset a) ↔ (w ∈ G.neighborFinset a) := by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨fun hu => (G.adj_comm w a).mp ((h a).mp ((G.adj_comm u a).mpr hu)),
          fun hw => (G.adj_comm u a).mp ((h a).mpr ((G.adj_comm w a).mpr hw))⟩
      by_cases huv : u ∈ G.neighborFinset a
      · rw [if_pos huv, if_pos (hiff.mp huv)]; ring
      · rw [if_neg huv, if_neg (fun hh => huv (hiff.mpr hh))]; ring

theorem lap_addEdge_mulVec_twinVec {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z)
    (hne : u ≠ w) :
    (lap (addEdge G u w) ℝ) *ᵥ twinVec u w = ((G.degree u : ℝ) + 2) • twinVec u w := by
  have hdeg : G.degree u = G.degree w := twin_degree_eq G h
  have hsum := sum_neighborFinset_twinVec G h
  have hnonadj : ¬ G.Adj u w := twin_not_adj G h
  ext a
  change ((addEdge G u w).lapMatrix ℝ *ᵥ twinVec u w) a =
    ((G.degree u : ℝ) + 2) * twinVec u w a
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  by_cases hau : a = u
  · rw [hau]
    rw [addEdge_neighborFinset_left G h hne]
    have hmem : w ∉ G.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset]; exact hnonadj
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_insert_of_notMem hmem,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
      Finset.sum_insert hmem, hsum u, add_zero]
    have hx : twinVec u w u = 1 := by simp [twinVec, hne, Ne.symm hne]
    have hxw : twinVec u w w = -1 := by simp [twinVec, hne, Ne.symm hne]
    rw [hx, hxw]
    push_cast
    ring
  · by_cases haw : a = w
    · rw [haw]
      rw [addEdge_neighborFinset_right G h hne]
      have hmem : u ∉ G.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset]
        exact fun hwu => hnonadj ((G.adj_comm u w).mpr hwu)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_insert_of_notMem hmem,
        SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
        Finset.sum_insert hmem, hsum w, add_zero]
      have hx : twinVec u w w = -1 := by simp [twinVec, hne, Ne.symm hne]
      have hxu : twinVec u w u = 1 := by simp [twinVec, hne, Ne.symm hne]
      rw [hxu, hx, hdeg]
      push_cast
      ring
    · rw [addEdge_neighborFinset_other G hau haw]
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        nsmul_eq_mul, hsum a, sub_zero]
      simp [twinVec, hau, haw]

theorem hasEigenvalue_addEdge_twin {u w : V} (h : ∀ z, G.Adj u z ↔ G.Adj w z)
    (hne : u ≠ w) :
    (lapEigenEnd (addEdge G u w)).HasEigenvalue ((G.degree u : ℝ) + 2) := by
  have hv : twinVec u w ≠ 0 := by
    intro hv0
    have h2 := twinVec_dot_self hne
    rw [hv0] at h2
    simp at h2
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := twinVec u w) ⟨?_, hv⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  simpa [lapEigenEnd, Matrix.mulVecLin_apply] using lap_addEdge_mulVec_twinVec G h hne

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

theorem star_eq_transpose_real {ι : Type*} (M : Matrix ι ι ℝ) : star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem star_kronecker_real (A : Matrix V V ℝ) (B : Matrix W W ℝ) :
    star (Matrix.kroneckerMap (· * ·) A B) =
      Matrix.kroneckerMap (· * ·) (star A) (star B) := by
  rw [star_eq_transpose_real]
  rw [← Matrix.kroneckerMap_transpose]
  rw [← star_eq_transpose_real, ← star_eq_transpose_real]

theorem cartesianProduct_charpoly :
    (lap (cartesianProduct G H) ℝ).charpoly =
      ∏ p : V × W, (Polynomial.X - Polynomial.C
        ((lap_isHermitian G).eigenvalues p.1 + (lap_isHermitian H).eigenvalues p.2)) := by
  classical
  let hG := lap_isHermitian G
  let hH := lap_isHermitian H
  let UG : Matrix V V ℝ := hG.eigenvectorUnitary
  let UH : Matrix W W ℝ := hH.eigenvectorUnitary
  let DG : Matrix V V ℝ := Matrix.diagonal (fun a => hG.eigenvalues a)
  let DH : Matrix W W ℝ := Matrix.diagonal (fun b => hH.eigenvalues b)
  let P : Matrix (V × W) (V × W) ℝ := Matrix.kroneckerMap (· * ·) UG UH
  let D : Matrix (V × W) (V × W) ℝ :=
    Matrix.kroneckerMap (· * ·) DG (1 : Matrix W W ℝ) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) DH
  have hLG : lap G ℝ = UG * DG * star UG := by
    have hs := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [UG, DG] using hs
  have hLH : lap H ℝ = UH * DH * star UH := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [UH, DH] using hs
  
  have hstarP : star P = Matrix.kroneckerMap (· * ·) (star UG) (star UH) :=
    star_kronecker_real UG UH
  have hstarPP : star P * P = 1 := by
    rw [hstarP, ← Matrix.mul_kronecker_mul]
    have h1 : star UG * UG = (1 : Matrix V V ℝ) := Unitary.coe_star_mul_self _
    have h2 : star UH * UH = (1 : Matrix W W ℝ) := Unitary.coe_star_mul_self _
    rw [h1, h2]
    exact Matrix.one_kronecker_one
  
  have hterm1 : P * Matrix.kroneckerMap (· * ·) DG (1 : Matrix W W ℝ) * star P =
      Matrix.kroneckerMap (· * ·) (lap G ℝ) (1 : Matrix W W ℝ) := by
    rw [hstarP, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have h1 : UG * DG * star UG = lap G ℝ := hLG.symm
    have h2 : UH * (1 : Matrix W W ℝ) * star UH = 1 := by
      rw [Matrix.mul_one]
      exact Unitary.coe_mul_star_self _
    rw [h1, h2]
  have hterm2 : P * Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) DH * star P =
      Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) (lap H ℝ) := by
    rw [hstarP, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have h1 : UG * (1 : Matrix V V ℝ) * star UG = 1 := by
      rw [Matrix.mul_one]
      exact Unitary.coe_mul_star_self _
    have h2 : UH * DH * star UH = lap H ℝ := hLH.symm
    rw [h1, h2]
  have hconj : P * D * star P = lap (cartesianProduct G H) ℝ := by
    rw [show D = Matrix.kroneckerMap (· * ·) DG (1 : Matrix W W ℝ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℝ) DH from rfl]
    rw [Matrix.mul_add, Matrix.add_mul, hterm1, hterm2, ← cartesianProduct_lap_kronecker]
  have hchar : (lap (cartesianProduct G H) ℝ).charpoly = D.charpoly := by
    conv_lhs => rw [← hconj]
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm P (D * star P), Matrix.mul_assoc,
      hstarPP, Matrix.mul_one]
  rw [hchar]
  simpa [D, DG, DH, hG, hH] using (charpoly_kronecker_lap_eigenvalues G H)

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem permMatrix_conj_apply (σ : Equiv.Perm V) (L : Matrix V V ℝ) (a b : V) :
    ((σ.permMatrix ℝ)ᵀ * L * σ.permMatrix ℝ) a b = L (σ.symm a) (σ.symm b) := by
  
  have hP : (σ.permMatrix ℝ)ᵀ =
      (σ.symm.toPEquiv).toMatrix := by
    rw [← PEquiv.toMatrix_symm σ.toPEquiv, Equiv.toPEquiv_symm]
  rw [hP]
  rw [PEquiv.toMatrix_toPEquiv_mul (σ.symm) L, PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.submatrix_apply]

theorem lap_perm_conj_of_iso {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) :
    lap H ℝ = (Equiv.Perm.permMatrix ℝ f.toEquiv)ᵀ * lap G ℝ *
      Equiv.Perm.permMatrix ℝ f.toEquiv := by
  ext a b
  rw [permMatrix_conj_apply]
  by_cases hab : a = b
  · subst hab
    rw [lap_diag, lap_diag]
    exact_mod_cast (f.symm.degree_eq a).symm
  · have hne : f.toEquiv.symm a ≠ f.toEquiv.symm b :=
      fun h => hab (f.toEquiv.symm.injective h)
    rw [lap_offdiag G hne, lap_offdiag H hab]
    have hiff : G.Adj (f.toEquiv.symm a) (f.toEquiv.symm b) ↔ H.Adj a b :=
      f.symm.map_adj_iff
    by_cases hadj : H.Adj a b
    · rw [if_pos (hiff.mpr hadj), if_pos hadj]
    · rw [if_neg (fun h => hadj (hiff.mp h)), if_neg hadj]

theorem iso_of_lap_perm_conj {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : Equiv.Perm V)
    (h : lap H ℝ = (σ.permMatrix ℝ)ᵀ * lap G ℝ * σ.permMatrix ℝ) :
    Nonempty (G ≃g H) := by
  have hentry : ∀ a b : V, lap H ℝ a b = lap G ℝ (σ.symm a) (σ.symm b) := by
    intro a b
    rw [h, permMatrix_conj_apply]
  refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩
  intro u v
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.irrefl]
  · have hne : σ u ≠ σ v := fun hh => huv (σ.injective hh)
    have hu : lap H ℝ (σ u) (σ v) = lap G ℝ u v := by
      simpa [Equiv.symm_apply_apply] using hentry (σ u) (σ v)
    rw [lap_offdiag H hne, lap_offdiag G huv] at hu
    constructor
    · intro hG
      by_contra hH
      rw [if_neg hH, if_pos hG] at hu
      norm_num at hu
    · intro hH
      by_contra hG
      rw [if_pos hH, if_neg hG] at hu
      norm_num at hu

theorem iso_iff_lap_perm_conj {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Nonempty (G ≃g H) ↔
      ∃ σ : Equiv.Perm V, lap H ℝ = (σ.permMatrix ℝ)ᵀ * lap G ℝ * σ.permMatrix ℝ := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toEquiv, lap_perm_conj_of_iso f⟩
  · rintro ⟨σ, h⟩
    exact iso_of_lap_perm_conj σ h

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def diffVec (a b : V) : V → ℝ := fun v => (if v = a then 1 else 0) - (if v = b then 1 else 0)

theorem diffVec_apply (a b v : V) :
    diffVec a b v = (if v = a then 1 else 0) - (if v = b then 1 else 0) := rfl

theorem cluster_disjoint_neighbors (C N : Finset V) (u0 : V) (hu0 : u0 ∈ C)
    (hcard : 2 ≤ C.card)
    (hind : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v)
    (hN : ∀ u ∈ C, G.neighborFinset u = N) : Disjoint C N := by
  rw [Finset.disjoint_left]
  intro u huC huN
  have h1 : 1 < C.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  obtain ⟨v, hvC, hvu⟩ : ∃ v ∈ C, v ≠ u := by
    by_cases h : u = a
    · exact ⟨b, hb, by rw [h]; exact hab.symm⟩
    · exact ⟨a, ha, fun hau => h hau.symm⟩
  have hadj : G.Adj v u := by
    have : u ∈ G.neighborFinset v := by rw [hN v hvC]; exact huN
    simpa [SimpleGraph.mem_neighborFinset] using this
  exact hind v hvC u huC hvu hadj

theorem cluster_degree (C N : Finset V) (s : ℕ)
    (hN : ∀ u ∈ C, G.neighborFinset u = N) (hNcard : N.card = s) {u : V} (hu : u ∈ C) :
    G.degree u = s := by
  rw [← hNcard, ← hN u hu]
  rfl

theorem lap_diffVec_of_cluster (C N : Finset V) (s : ℕ) (u0 : V)
    (hu0 : u0 ∈ C) (hind : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v)
    (hN : ∀ u ∈ C, G.neighborFinset u = N) (hNcard : N.card = s)
    {u : V} (hu : u ∈ C) :
    lap G ℝ *ᵥ diffVec u u0 = (s : ℝ) • diffVec u u0 := by
  ext v
  change (G.lapMatrix ℝ *ᵥ diffVec u u0) v = (s : ℝ) * diffVec u u0 v
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  by_cases hvC : v ∈ C
  · 
    have hw : ∀ x ∈ G.neighborFinset v, diffVec u u0 x = 0 := by
      intro x hx
      have hadjvx : G.Adj v x := by simpa [SimpleGraph.mem_neighborFinset] using hx
      have hxne : x ≠ v := SimpleGraph.Adj.ne hadjvx |>.symm
      have hxC : x ∉ C := by
        intro hxC
        exact hind v hvC x hxC (Ne.symm hxne) hadjvx
      have hxu : x ≠ u := fun h => hxC (h ▸ hu)
      have hxb : x ≠ u0 := fun h => hxC (h ▸ hu0)
      simp [diffVec, hxu, hxb]
    rw [Finset.sum_congr rfl (fun x hx => by rw [hw x hx, sub_zero]),
      Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      cluster_degree G C N s hN hNcard hvC, nsmul_eq_mul]
  · 
    have hwv : diffVec u u0 v = 0 := by
      have h1 : v ≠ u := fun h => hvC (h ▸ hu)
      have h2 : v ≠ u0 := fun h => hvC (h ▸ hu0)
      simp [diffVec, h1, h2]
    have hsum : ∑ x ∈ G.neighborFinset v, diffVec u u0 x = 0 := by
      simp only [diffVec, Finset.sum_sub_distrib]
      have h1 : ∑ x ∈ G.neighborFinset v, (if x = u then (1 : ℝ) else 0) =
          if u ∈ G.neighborFinset v then 1 else 0 := by
        rw [Finset.sum_ite_eq']
      have h2 : ∑ x ∈ G.neighborFinset v, (if x = u0 then (1 : ℝ) else 0) =
          if u0 ∈ G.neighborFinset v then 1 else 0 := by
        rw [Finset.sum_ite_eq']
      rw [h1, h2]
      have hiff : (u ∈ G.neighborFinset v) ↔ (u0 ∈ G.neighborFinset v) := by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hadj
          have hvN : v ∈ N := by
            have : v ∈ G.neighborFinset u := by
              simpa [SimpleGraph.mem_neighborFinset] using hadj.symm
            rwa [hN u hu] at this
          have hv2 : v ∈ G.neighborFinset u0 := by rw [hN u0 hu0]; exact hvN
          exact (SimpleGraph.adj_comm G v u0).mpr (by simpa [SimpleGraph.mem_neighborFinset] using hv2)
        · intro hadj
          have hvN : v ∈ N := by
            have : v ∈ G.neighborFinset u0 := by
              simpa [SimpleGraph.mem_neighborFinset] using hadj.symm
            rwa [hN u0 hu0] at this
          have hv2 : v ∈ G.neighborFinset u := by rw [hN u hu]; exact hvN
          exact (SimpleGraph.adj_comm G v u).mpr (by simpa [SimpleGraph.mem_neighborFinset] using hv2)
      by_cases huv : u ∈ G.neighborFinset v
      · rw [if_pos huv, if_pos (hiff.mp huv)]; ring
      · rw [if_neg huv, if_neg (fun h => huv (hiff.mpr h))]; ring
    rw [hwv]
    simp only [zero_sub, Finset.sum_neg_distrib, hsum, neg_zero, mul_zero]

theorem cluster_eigenvalue_multiplicity (C N : Finset V) (s : ℕ) (u0 : V)
    (hu0 : u0 ∈ C) (hcard : 2 ≤ C.card)
    (hind : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v)
    (hN : ∀ u ∈ C, G.neighborFinset u = N) (hNcard : N.card = s) :
    C.card - 1 ≤ Module.finrank ℝ ((lapEnd G).eigenspace (s : ℝ)) := by
  classical
  
  let Idx := {u : V // u ∈ C ∧ u ≠ u0}
  let vec : Idx → (lapEnd G).eigenspace (s : ℝ) := fun p =>
    ⟨diffVec p.1 u0, by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      exact lap_diffVec_of_cluster G C N s u0 hu0 hind hN hNcard p.2.1⟩
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hfun : ∑ q, g q • (vec q : V → ℝ) = 0 := by
      have := Subtype.ext_iff.mp hg
      simpa using this
    have hcongr := congrFun hfun p.1
    
    rw [Finset.sum_apply] at hcongr
    have hsingle : ∑ q : Idx, (g q • (vec q : V → ℝ)) p.1 = g p := by
      rw [Finset.sum_eq_single p]
      · simp [vec, diffVec, Pi.smul_apply, p.2.2]
      · intro q _ hq
        
        have hqC : q.1 ∈ C := q.2.1
        have hqne : q.1 ≠ u0 := q.2.2
        by_cases hqi : q.1 = p.1
        · 
          exfalso
          apply hq
          exact Subtype.ext hqi
        · simp [vec, diffVec, Pi.smul_apply, hqi, Ne.symm hqi, p.2.2]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hsingle] at hcongr
    simpa using hcongr
  have hcardidx : Fintype.card Idx = C.card - 1 := by
    rw [Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun u => u ∈ C ∧ u ≠ u0)) = C.erase u0 from by
      ext u
      simp [Finset.mem_erase]
      tauto]
    exact Finset.card_erase_of_mem hu0
  have := hli.fintype_card_le_finrank
  rwa [hcardidx] at this

theorem clusters_eigenvalue_multiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C N : ι → Finset V) (s : ℕ) (u0 : ι → V)
    (hu0 : ∀ i, u0 i ∈ C i) (hcard : ∀ i, 2 ≤ (C i).card)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hind : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → ¬ G.Adj u v)
    (hN : ∀ i, ∀ u ∈ C i, G.neighborFinset u = N i)
    (hNcard : ∀ i, (N i).card = s) :
    (∑ i, ((C i).card - 1)) ≤ Module.finrank ℝ ((lapEnd G).eigenspace (s : ℝ)) := by
  classical
  let Idx := Σ i : ι, {u : V // u ∈ C i ∧ u ≠ u0 i}
  let vec : Idx → (lapEnd G).eigenspace (s : ℝ) := fun p =>
    ⟨diffVec p.2.1 (u0 p.1), by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      exact lap_diffVec_of_cluster G (C p.1) (N p.1) s (u0 p.1) (hu0 p.1)
        (hind p.1) (hN p.1) (hNcard p.1) p.2.2.1⟩
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hfun : ∑ q, g q • (vec q : V → ℝ) = 0 := by
      have := Subtype.ext_iff.mp hg
      simpa using this
    have hcongr := congrFun hfun p.2.1
    rw [Finset.sum_apply] at hcongr
    rw [Fintype.sum_sigma] at hcongr
    
    rw [Finset.sum_eq_single p.1] at hcongr
    · 
      rw [Finset.sum_eq_single p.2] at hcongr
      · simpa [vec, diffVec, Pi.smul_apply, p.2.2.2] using hcongr
      · intro q _ hq
        by_cases hq1 : q.1 = p.2.1
        · exfalso
          exact hq (Subtype.ext hq1)
        · simp [vec, diffVec, Pi.smul_apply, hq1, Ne.symm hq1, p.2.2.2]
      · intro hp
        exact absurd (Finset.mem_univ p.2) hp
    · 
      intro i _ hi
      apply Finset.sum_eq_zero
      intro q _
      have hqi : i ≠ p.1 := hi
      have hqC : q.1 ∈ C i := q.2.1
      have hu0C : u0 i ∈ C i := hu0 i
      have hpC : p.2.1 ∈ C p.1 := p.2.2.1
      have hleft := Finset.disjoint_left.mp (hdisj i p.1 hqi)
      have hne1 : p.2.1 ≠ q.1 := by
        intro h
        exact hleft hqC (h ▸ hpC)
      have hne2 : p.2.1 ≠ u0 i := by
        intro h
        exact hleft hu0C (h ▸ hpC)
      simp [vec, diffVec, Pi.smul_apply, hne1, hne2]
    · intro hp
      exact absurd (Finset.mem_univ p.1) hp
  have hcardidx : Fintype.card Idx = ∑ i, ((C i).card - 1) := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun u => u ∈ C i ∧ u ≠ u0 i)) = (C i).erase (u0 i) from by
      ext u
      simp [Finset.mem_erase]
      tauto]
    exact Finset.card_erase_of_mem (hu0 i)
  have := hli.fintype_card_le_finrank
  rwa [hcardidx] at this

theorem clique_eigenvalue_multiplicity [Nonempty V]
    (C : Finset V) (u0 : V) (hu0 : u0 ∈ C) (hcard : 2 ≤ C.card)
    (hclique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (hcommon : ∀ u ∈ C, ∀ v : V, v ∉ C → (G.Adj u v ↔ G.Adj u0 v))
    (s : ℕ) (hdeg : ∀ u ∈ C, G.degree u = s) :
    C.card - 1 ≤ Module.finrank ℝ ((lapEnd G).eigenspace ((s : ℝ) + 1)) := by
  classical
  by_cases htop : s = Fintype.card V - 1
  · 
    have hzero : ∀ u ∈ C, (Gᶜ).degree u = 0 := by
      intro u hu
      rw [SimpleGraph.degree_compl, hdeg u hu, htop]
      omega
    
    have hinj : Function.Injective
        (fun u : {u // u ∈ C} => (Gᶜ).connectedComponentMk u.1) := by
      intro a b hab
      by_contra hne
      rcases a with ⟨a', ha'⟩
      rcases b with ⟨b', hb'⟩
      have hneq : a' ≠ b' := fun h => hne (Subtype.ext h)
      have hreach : (Gᶜ).Reachable a' b' := SimpleGraph.ConnectedComponent.exact hab
      have hno : ∀ w, ¬ (Gᶜ).Adj a' w := by
        intro w hw
        have hpos : 0 < (Gᶜ).degree a' :=
          (Gᶜ).degree_pos_iff_exists_adj a' |>.mpr ⟨w, hw⟩
        rw [hzero a' ha'] at hpos
        omega
      obtain ⟨p⟩ := hreach
      have hlen : p.length = 0 := by
        cases p with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hno _)
      exact hneq (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
    have hcardcomp : C.card ≤ Fintype.card (Gᶜ).ConnectedComponent := by
      have hc : Fintype.card {u // u ∈ C} = C.card := by
        rw [Fintype.card_subtype]
        rw [show (Finset.univ.filter (fun u => u ∈ C)) = C from by
          ext u; simp]
      rw [← hc]
      exact Fintype.card_le_of_injective _ hinj
    have hmn : Module.finrank ℝ ((lapEnd G).eigenspace ((Fintype.card V : ℝ))) =
        Fintype.card (Gᶜ).ConnectedComponent - 1 := finrank_eigenspace_n G
    have htgt : (s : ℝ) + 1 = (Fintype.card V : ℝ) := by
      have h1 : s + 1 = Fintype.card V := by
        rw [htop]
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      exact_mod_cast h1
    rw [htgt, hmn]
    exact Nat.sub_le_sub_right hcardcomp 1
  · 
    have hlt : s < Fintype.card V - 1 := by
      have hdeg_lt : s < Fintype.card V := by
        rw [← hdeg u0 hu0]
        exact SimpleGraph.degree_lt_card_verts u0
      omega
    let n₀ : ℕ := Fintype.card V
    let s' : ℕ := n₀ - 1 - s
    let N : Finset V := (Gᶜ).neighborFinset u0
    have hs'pos : 0 < s' := by
      show 0 < n₀ - 1 - s
      omega
    have hind' : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ (Gᶜ).Adj u v := by
      intro u hu v hv huv hadj
      rw [SimpleGraph.compl_adj] at hadj
      exact hadj.2 (hclique u hu v hv huv)
    have hN : ∀ u ∈ C, (Gᶜ).neighborFinset u = N := by
      intro u hu
      ext x
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      by_cases hx : x ∈ C
      · have h1 : ¬ (Gᶜ).Adj u x := by
          rw [SimpleGraph.compl_adj]
          rintro ⟨hne, hG⟩
          exact hG (hclique u hu x hx hne)
        have h2 : ¬ (Gᶜ).Adj u0 x := by
          rw [SimpleGraph.compl_adj]
          rintro ⟨hne, hG⟩
          exact hG (hclique u0 hu0 x hx hne)
        exact iff_of_false h1 h2
      · have hux : u ≠ x := fun h => hx (h ▸ hu)
        have h0x : u0 ≠ x := fun h => hx (h ▸ hu0)
        rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
        have hc : G.Adj u x ↔ G.Adj u0 x := hcommon u hu x hx
        exact ⟨fun h => ⟨h0x, fun h' => h.2 (hc.mpr h')⟩,
          fun h => ⟨hux, fun h' => h.2 (hc.mp h')⟩⟩
    have hNcard : N.card = s' := by
      show ((Gᶜ).neighborFinset u0).card = s'
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_compl,
        hdeg u0 hu0]
    have hcluster := cluster_eigenvalue_multiplicity (Gᶜ) C N s' u0 hu0 hcard
      hind' hN hNcard
    have hs'R : ((s' : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast hs'pos.ne'
    have hcast : (Fintype.card V : ℝ) - ((s' : ℕ) : ℝ) = (s : ℝ) + 1 := by
      have hsum : s' + s + 1 = Fintype.card V := by
        show n₀ - 1 - s + s + 1 = Fintype.card V
        omega
      have hsum' : ((s' : ℕ) : ℝ) + (s : ℝ) + 1 = (Fintype.card V : ℝ) := by
        exact_mod_cast hsum
      linarith
    have hnsub : (Fintype.card V : ℝ) - ((s' : ℕ) : ℝ) ≠ 0 := by
      rw [hcast]; positivity
    rw [show (s : ℝ) + 1 = (Fintype.card V : ℝ) - ((s' : ℕ) : ℝ) from hcast.symm]
    rw [eigenspace_compl_eq G (t := ((s' : ℕ) : ℝ)) hs'R hnsub] at hcluster
    exact hcluster

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def pendantSet : Finset V := univ.filter (fun u => G.degree u = 1)

def pendantNeighborSet : Finset V :=
  univ.filter (fun w => ∃ u, G.Adj u w ∧ G.degree u = 1)

def pendantsAt (w : V) : Finset V :=
  univ.filter (fun u => G.Adj u w ∧ G.degree u = 1)

theorem mem_pendantSet {u : V} : u ∈ pendantSet G ↔ G.degree u = 1 := by
  simp [pendantSet]

theorem mem_pendantsAt {w u : V} : u ∈ pendantsAt G w ↔ G.Adj u w ∧ G.degree u = 1 := by
  simp [pendantsAt]

theorem mem_pendantNeighborSet {w : V} :
    w ∈ pendantNeighborSet G ↔ ∃ u, G.Adj u w ∧ G.degree u = 1 := by
  simp [pendantNeighborSet]

theorem pendant_adj_unique {u w w' : V} (hdeg : G.degree u = 1)
    (h1 : G.Adj u w) (h2 : G.Adj u w') : w = w' := by
  have hcard : (G.neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hw : w ∈ G.neighborFinset u := by
    simpa [SimpleGraph.mem_neighborFinset] using h1
  have hw' : w' ∈ G.neighborFinset u := by
    simpa [SimpleGraph.mem_neighborFinset] using h2
  exact (Finset.card_le_one.mp (by omega)) w hw w' hw'

theorem mem_pendantSet_iff_exists {u : V} :
    u ∈ pendantSet G ↔ ∃ w, u ∈ pendantsAt G w := by
  rw [mem_pendantSet]
  constructor
  · intro h
    have hpos : 0 < G.degree u := by omega
    obtain ⟨w, hw⟩ := G.degree_pos_iff_exists_adj u |>.mp hpos
    exact ⟨w, (mem_pendantsAt G (w := w) (u := u)).mpr ⟨hw, h⟩⟩
  · rintro ⟨w, hw⟩
    exact ((mem_pendantsAt G (w := w) (u := u)).mp hw).2

theorem pendantNeighborSet_nonempty_iff {w : V} :
    w ∈ pendantNeighborSet G ↔ (pendantsAt G w).Nonempty := by
  constructor
  · intro h
    rw [mem_pendantNeighborSet] at h
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, (mem_pendantsAt G (w := w) (u := u)).mpr ⟨h1, h2⟩⟩
  · rintro ⟨u, hu⟩
    rw [mem_pendantNeighborSet]
    exact ⟨u, ((mem_pendantsAt G (w := w) (u := u)).mp hu).1,
      ((mem_pendantsAt G (w := w) (u := u)).mp hu).2⟩

theorem pendantsAt_disjoint {w₁ w₂ : V} (hne : w₁ ≠ w₂) :
    Disjoint (pendantsAt G w₁) (pendantsAt G w₂) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have h1 := (mem_pendantsAt G (w := w₁) (u := u)).mp hu1
  have h2 := (mem_pendantsAt G (w := w₂) (u := u)).mp hu2
  exact hne (pendant_adj_unique G h1.2 h1.1 h2.1)

theorem pendantSet_eq_biUnion :
    pendantSet G = (pendantNeighborSet G).biUnion (pendantsAt G) := by
  ext u
  rw [mem_pendantSet_iff_exists, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (pendantNeighborSet_nonempty_iff G).mpr ⟨u, hw⟩, hw⟩
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

theorem sum_card_sub_one_biUnion {ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (A : ι → Finset V)
    (hdisj : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (A x) (A y))
    (hne : ∀ x ∈ Q, (A x).Nonempty) :
    (∑ x ∈ Q, ((A x).card - 1)) = (Q.biUnion A).card - Q.card := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert w Q hw ih =>
      have hdisj' : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (A x) (A y) :=
        fun x hx y hy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hne' : ∀ x ∈ Q, (A x).Nonempty :=
        fun x hx => hne x (Finset.mem_insert_of_mem hx)
      have ih' := ih hdisj' hne'
      have hne_w : (A w).Nonempty := hne w (Finset.mem_insert_self w Q)
      have hcardS : (Q.biUnion A).card = ∑ x ∈ Q, (A x).card :=
        Finset.card_biUnion hdisj'
      have hQle : Q.card ≤ (Q.biUnion A).card := by
        rw [hcardS]
        calc Q.card = ∑ x ∈ Q, 1 := by simp
          _ ≤ ∑ x ∈ Q, (A x).card :=
            Finset.sum_le_sum (fun x hx => Finset.card_pos.mpr (hne' x hx))
      have hdisj_w : Disjoint (A w) (Q.biUnion A) := by
        rw [Finset.disjoint_left]
        intro x hx hxU
        obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hxU
        have hdy : Disjoint (A w) (A y) :=
          hdisj w (Finset.mem_insert_self w Q) y (Finset.mem_insert_of_mem hy)
            (fun h => hw (h ▸ hy))
        exact (Finset.disjoint_left.mp hdy) hx hxy
      rw [Finset.sum_insert hw, Finset.biUnion_insert, ih', Finset.card_insert_of_notMem hw,
        Finset.card_union_of_disjoint hdisj_w]
      have hwcard : 1 ≤ (A w).card := Finset.card_pos.mpr hne_w
      omega

theorem sum_pendantsAt_sub_one :
    (∑ w ∈ pendantNeighborSet G, ((pendantsAt G w).card - 1)) =
      (pendantSet G).card - (pendantNeighborSet G).card := by
  classical
  have hdisj : ∀ x ∈ pendantNeighborSet G, ∀ y ∈ pendantNeighborSet G, x ≠ y →
      Disjoint (pendantsAt G x) (pendantsAt G y) :=
    fun x _ y _ h => pendantsAt_disjoint G h
  have hne : ∀ x ∈ pendantNeighborSet G, (pendantsAt G x).Nonempty :=
    fun x hx => (pendantNeighborSet_nonempty_iff G).mp hx
  rw [sum_card_sub_one_biUnion (pendantNeighborSet G) (pendantsAt G) hdisj hne,
    ← pendantSet_eq_biUnion G]

theorem pendant_eigenvalue_multiplicity [Nonempty V] :
    (pendantSet G).card - (pendantNeighborSet G).card ≤
      Module.finrank ℝ ((lapEnd G).eigenspace ((1 : ℕ) : ℝ)) := by
  classical
  
  let Q₁ : Finset V := (pendantNeighborSet G).filter (fun w => 2 ≤ (pendantsAt G w).card)
  let ι := {w : V // w ∈ Q₁}
  have hcardι : ∀ i : ι, 2 ≤ (pendantsAt G i.1).card := fun i => (Finset.mem_filter.mp i.2).2
  have hneι : ∀ i : ι, (pendantsAt G i.1).Nonempty := fun i => by
    have := hcardι i; exact Finset.card_pos.mp (by omega)
  let C : ι → Finset V := fun i => pendantsAt G i.1
  let N : ι → Finset V := fun i => {i.1}
  let u0 : ι → V := fun i => Classical.choose (hneι i)
  have hu0 : ∀ i, u0 i ∈ C i := fun i => Classical.choose_spec (hneι i)
  
  have hN : ∀ i, ∀ u ∈ C i, G.neighborFinset u = N i := by
    intro i u hu
    have hdeg : G.degree u = 1 := ((mem_pendantsAt G (w := i.1) (u := u)).mp hu).2
    have hadj : G.Adj u i.1 := ((mem_pendantsAt G (w := i.1) (u := u)).mp hu).1
    have hmem : i.1 ∈ G.neighborFinset u := by
      simpa [SimpleGraph.mem_neighborFinset] using hadj
    have huniq : ∀ y ∈ G.neighborFinset u, y = i.1 := by
      intro y hy
      have hyadj : G.Adj u y := by simpa [SimpleGraph.mem_neighborFinset] using hy
      exact pendant_adj_unique G hdeg hyadj hadj
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩
  have hNcard : ∀ i, (N i).card = 1 := fun i => by simp [N]
  
  have hind : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → ¬ G.Adj u v := by
    intro i u hu v hv huv hadj
    have hdeg_u : G.degree u = 1 := ((mem_pendantsAt G (w := i.1) (u := u)).mp hu).2
    have hadj_uw : G.Adj u i.1 := ((mem_pendantsAt G (w := i.1) (u := u)).mp hu).1
    have hadj_vw : G.Adj v i.1 := ((mem_pendantsAt G (w := i.1) (u := v)).mp hv).1
    have hcard : (G.neighborFinset u).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u]
    have hmem_v : v ∈ G.neighborFinset u := by
      simpa [SimpleGraph.mem_neighborFinset] using hadj
    have hmem_w : i.1 ∈ G.neighborFinset u := by
      simpa [SimpleGraph.mem_neighborFinset] using hadj_uw
    have hvw : v = i.1 := (Finset.card_le_one.mp (by omega)) v hmem_v i.1 hmem_w
    subst hvw
    exact G.loopless.irrefl i.1 hadj_vw
  
  have hdisj : ∀ i j : ι, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    have hne_ij : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact pendantsAt_disjoint G hne_ij
  
  have hcluster := clusters_eigenvalue_multiplicity G C N 1 u0 hu0 hcardι hdisj hind hN hNcard
  
  have hsumι : (∑ i : ι, ((C i).card - 1)) =
      ∑ w ∈ Q₁, ((pendantsAt G w).card - 1) := by
    rw [← Finset.sum_attach Q₁ (fun w => ((pendantsAt G w).card - 1))]
    rfl
  have hsumQ : (∑ w ∈ Q₁, ((pendantsAt G w).card - 1)) =
      ∑ w ∈ pendantNeighborSet G, ((pendantsAt G w).card - 1) := by
    have hQ₁ : Q₁ = (pendantNeighborSet G).filter (fun w => 2 ≤ (pendantsAt G w).card) := rfl
    rw [hQ₁, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h2 : 2 ≤ (pendantsAt G w).card
    · simp [h2]
    · have hpos : 0 < (pendantsAt G w).card :=
        Finset.card_pos.mpr ((pendantNeighborSet_nonempty_iff G).mp hw)
      have h1 : (pendantsAt G w).card = 1 := by omega
      simp [h2, h1]
  rw [hsumι, hsumQ, sum_pendantsAt_sub_one G] at hcluster
  exact hcluster

end LapSurvey

namespace LapSurvey

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable instance instFintypeEdgeSet (T : SimpleGraph V) : Fintype T.edgeSet :=
  Fintype.ofFinite _

theorem spanningTreeCount_of_isTree (hG : G.IsTree) : spanningTreeCount G = 1 := by
  classical
  have hsingle : ∀ S : {S : SimpleGraph V // S ≤ G ∧ S.IsTree},
      S = ⟨G, le_rfl, hG⟩ := by
    rintro ⟨S, hle, hS⟩
    haveI hSfin : Fintype S.edgeSet := by infer_instance
    have hcardS : S.edgeFinset.card + 1 = Fintype.card V := hS.card_edgeFinset
    have hcardG : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
    have hssub : S.edgeFinset ⊆ G.edgeFinset :=
      SimpleGraph.edgeFinset_subset_edgeFinset.mpr hle
    have heq : S.edgeFinset = G.edgeFinset :=
      Finset.eq_of_subset_of_card_le hssub (by omega)
    exact Subtype.ext (SimpleGraph.edgeFinset_inj.mp heq)
  rw [spanningTreeCount, Fintype.card_eq_one_iff]
  exact ⟨⟨G, le_rfl, hG⟩, fun S => hsingle S⟩

theorem spanningTreeCount_mono {H : SimpleGraph V} [DecidableRel H.Adj] (h : G ≤ H) :
    spanningTreeCount G ≤ spanningTreeCount H := by
  classical
  
  let f : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} →
      {T : SimpleGraph V // T ≤ H ∧ T.IsTree} := fun T =>
    ⟨T.1, le_trans T.2.1 h, T.2.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have : (f a).1 = (f b).1 := congrArg Subtype.val hab
    exact Subtype.ext this
  rw [spanningTreeCount, spanningTreeCount]
  exact Fintype.card_le_of_injective f hf

theorem spanningTreeCount_pos_of_isTree_le {T : SimpleGraph V} [DecidableRel T.Adj]
    (hle : T ≤ G) (hT : T.IsTree) : 0 < spanningTreeCount G := by
  classical
  haveI : Nonempty {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := ⟨⟨T, hle, hT⟩⟩
  rw [spanningTreeCount]
  exact Fintype.card_pos

noncomputable def spanningTreeEquivEdgeSets :
    {T : SimpleGraph V // T ≤ G ∧ T.IsTree} ≃
      {E : Set (Sym2 V) // E ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet E).IsTree} where
  toFun T :=
    ⟨T.1.edgeSet, (fun e he => (SimpleGraph.edgeSet_subset_edgeSet.mpr T.2.1) he), by
      rw [fromEdgeSet_edgeSet]
      exact T.2.2⟩
  invFun E :=
    ⟨SimpleGraph.fromEdgeSet E.1,
      (fromEdgeSet_le G).mpr (by
        intro e he
        exact E.2.1 he.1),
      E.2.2⟩
  left_inv T := by
    apply Subtype.ext
    exact fromEdgeSet_edgeSet T.1
  right_inv E := by
    apply Subtype.ext
    show (SimpleGraph.fromEdgeSet (E.1 : Set (Sym2 V))).edgeSet = E.1
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · intro he
      exact he.1
    · intro he
      refine ⟨he, ?_⟩
      intro hd
      exact (SimpleGraph.edgeSet_subset_compl_diagSet G) (E.2.1 he) hd

theorem spanningTreeCount_eq_card_edgeSets :
    spanningTreeCount G = Nat.card
      {E : Set (Sym2 V) // E ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet E).IsTree} := by
  classical
  rw [spanningTreeCount, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (spanningTreeEquivEdgeSets G)

theorem spanningTreeCount_eq_zero_of_not_connected (hnc : ¬ G.Connected) :
    spanningTreeCount G = 0 := by
  classical
  rw [spanningTreeCount]
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun S => ?_⟩
  obtain ⟨T, hle, hT⟩ := S
  apply hnc
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, hT.connected.nonempty⟩
  obtain ⟨p⟩ := hT.connected u v
  exact ⟨p.mapLe hle⟩

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def maxDeg (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

theorem degree_le_maxDeg (v : V) : G.degree v ≤ maxDeg G :=
  Finset.le_sup (s := Finset.univ) (f := fun u => G.degree u) (Finset.mem_univ v)

theorem norm_lap_offdiag {i j : V} (hij : i ≠ j) :
    ‖lap G ℝ i j‖ = if G.Adj i j then (1 : ℝ) else 0 := by
  rw [lap_offdiag G hij]
  split_ifs <;> simp

theorem sum_norm_lap_erase (i : V) :
    ∑ j ∈ Finset.univ.erase i, ‖lap G ℝ i j‖ = (G.degree i : ℝ) := by
  have h : ∀ j ∈ Finset.univ.erase i, ‖lap G ℝ i j‖ =
      (if G.Adj i j then (1 : ℝ) else 0) := by
    intro j hj
    exact norm_lap_offdiag G (Finset.ne_of_mem_erase hj).symm
  rw [Finset.sum_congr rfl h]
  have hsplit := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j => if G.Adj i j then (1 : ℝ) else 0) (a := i) (Finset.mem_univ i)
  rw [show (if G.Adj i i then (1 : ℝ) else 0) = 0 from by simp, add_zero] at hsplit
  rw [hsplit, SimpleGraph.degree_eq_sum_if_adj]

theorem lap_eigenvalue_mem_ball {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (lap G ℝ)) μ) :
    ∃ k, μ ∈ Metric.closedBall (lap G ℝ k k) (G.degree k : ℝ) := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  refine ⟨k, ?_⟩
  rw [sum_norm_lap_erase G k] at hk
  simpa [lap_diag] using hk

theorem lap_eigenvalue_le_two_maxDeg {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (lap G ℝ)) μ) :
    μ ≤ 2 * (maxDeg G : ℝ) := by
  obtain ⟨k, hk⟩ := lap_eigenvalue_mem_ball G hμ
  rw [Metric.mem_closedBall, Real.dist_eq, lap_diag] at hk
  have h1 : μ - (G.degree k : ℝ) ≤ (G.degree k : ℝ) :=
    (abs_le.mp hk).2
  have h2 : (G.degree k : ℝ) ≤ (maxDeg G : ℝ) := by
    exact_mod_cast degree_le_maxDeg G k
  linarith

theorem eigenvalues_le_two_maxDeg (i : V) :
    (lap_isHermitian G).eigenvalues i ≤ 2 * (maxDeg G : ℝ) := by
  apply lap_eigenvalue_le_two_maxDeg G
  refine Module.End.HasEigenvalue.of_mem_spectrum ?_
  rw [Matrix.spectrum_toLin']
  exact (lap_isHermitian G).eigenvalues_mem_spectrum_real i

theorem lap_eigenvalue_le_two_edges (i : V) :
    (lap_isHermitian G).eigenvalues i ≤ 2 * (G.edgeFinset.card : ℝ) := by
  have hsum : (∑ j, (lap_isHermitian G).eigenvalues j) =
      2 * (G.edgeFinset.card : ℝ) := by
    have h := lap_sum_eigenvalues_eq_two_edges G
    simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using h
  have hle := Finset.single_le_sum
    (f := fun j => (lap_isHermitian G).eigenvalues j)
    (fun j _ => lap_eigenvalues_nonneg G j) (Finset.mem_univ i)
  linarith

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_zero_eigenvalues₀ [Nonempty V] :
    Fintype.card {j : Fin (Fintype.card V) // (lap_isHermitian G).eigenvalues₀ j = 0} =
      Fintype.card G.ConnectedComponent := by
  classical
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [← card_zero_eigenvalues G]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun j => ⟨e j.1, ?_⟩
      invFun := fun i => ⟨e.symm i.1, ?_⟩
      left_inv := fun j => by ext; simp
      right_inv := fun i => by ext; simp }
  · have h : (lap_isHermitian G).eigenvalues (e j.1) =
        (lap_isHermitian G).eigenvalues₀ j.1 := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    exact h.trans j.2
  · have h : (lap_isHermitian G).eigenvalues i.1 =
        (lap_isHermitian G).eigenvalues₀ (e.symm i.1) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    exact h.symm.trans i.2

theorem algConnectivity_nonneg [Nonempty V] : 0 ≤ algConnectivity G := by
  rw [algConnectivity]
  split_ifs with h
  · exact lap_eigenvalues₀_nonneg G _
  · exact le_refl 0

theorem algConnectivity_pos_iff_connected [Nonempty V]
    (h2 : 2 ≤ Fintype.card V) :
    0 < algConnectivity G ↔ G.Connected := by
  classical
  let n := Fintype.card V
  let idx : Fin n := ⟨n - 2, by omega⟩
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hidx_le : idx ≤ lastIdx := by
    rw [Fin.le_def]; simp [idx, lastIdx]; omega
  have hlast : (lap_isHermitian G).eigenvalues₀ lastIdx = 0 :=
    eigenvalues₀_last_eq_zero G
  have hidx_ac : algConnectivity G = (lap_isHermitian G).eigenvalues₀ idx := by
    unfold algConnectivity
    rw [dif_pos h2]
  have hcard0 := card_zero_eigenvalues₀ G
  constructor
  · rw [hidx_ac]
    intro hpos
    by_contra hnc
    have hnc2 : 2 ≤ Fintype.card G.ConnectedComponent :=
      (not_connected_iff_two_le_card_connectedComponent G).mp hnc
    have hZ2 : 2 ≤ Fintype.card {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0} := by
      rw [hcard0]; exact hnc2
    have hZsub : ∀ j : {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0}, j.1 = lastIdx := by
      intro j
      by_contra hj
      have hjle : j.1 ≤ idx := by
        rw [Fin.le_def]
        have hlt := j.1.isLt
        have hne : j.1.val ≠ n - 1 := by
          intro h
          exact hj (Fin.ext (by simp [lastIdx]; exact h))
        simp [idx]
        omega
      have hle := (lap_isHermitian G).eigenvalues₀_antitone hjle
      rw [j.2] at hle
      linarith
    have hZle1 : Fintype.card {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0} ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro a b
      ext
      rw [hZsub a, hZsub b]
    omega
  · intro hc
    rw [hidx_ac]
    by_contra hzero
    have hidx_eq0 : (lap_isHermitian G).eigenvalues₀ idx = 0 :=
      le_antisymm (le_of_not_gt hzero) (lap_eigenvalues₀_nonneg G idx)
    have hconncomp : Fintype.card G.ConnectedComponent = 1 :=
      (connected_iff_card_connectedComponent_eq_one G).mp hc
    have hZ1 : Fintype.card {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0} = 1 := by
      rw [hcard0, hconncomp]
    have hidx_ne_last : idx ≠ lastIdx := by
      intro h
      have := congrArg Fin.val h
      simp [idx, lastIdx] at this
      omega
    have hle1 : Fintype.card {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0} ≤ 1 := by
      omega
    have heq := (Fintype.card_le_one_iff.mp hle1)
      (⟨idx, hidx_eq0⟩ : {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0})
      (⟨lastIdx, hlast⟩ : {j : Fin n // (lap_isHermitian G).eigenvalues₀ j = 0})
    exact hidx_ne_last (congrArg Subtype.val heq)

theorem algConnectivity_eq_zero_iff_not_connected [Nonempty V]
    (h2 : 2 ≤ Fintype.card V) :
    algConnectivity G = 0 ↔ ¬ G.Connected := by
  constructor
  · intro hzero hc
    have hpos := (algConnectivity_pos_iff_connected G h2).mpr hc
    linarith
  · intro hnc
    have hnp : ¬ (0 < algConnectivity G) :=
      fun h => hnc ((algConnectivity_pos_iff_connected G h2).mp h)
    exact le_antisymm (le_of_not_gt hnp) (algConnectivity_nonneg G)

end LapSurvey

namespace LapSurvey

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_sq_diff_identity (x : V → ℝ) :
    ∑ p : V × V, (x p.1 - x p.2) ^ 2 =
      2 * ((Fintype.card V : ℝ) * ∑ i, (x i) ^ 2 - (∑ i, x i) ^ 2) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∑ i : V, ∑ j ∈ (Finset.univ : Finset V), (x i) ^ 2 =
      (Fintype.card V : ℝ) * ∑ i, (x i) ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ i : V, ∑ j, (x j) ^ 2 = (Fintype.card V : ℝ) * ∑ i, (x i) ^ 2 := by
    rw [Finset.sum_comm]
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum] using h1
  have h3 : ∑ i, ∑ j, 2 * x i * x j = 2 * (∑ i, x i) ^ 2 := by
    calc ∑ i, ∑ j, 2 * x i * x j
        = ∑ i, ∑ j, 2 * (x i * x j) := by simp [mul_assoc]
      _ = ∑ i, 2 * ∑ j, x i * x j := by simp [Finset.mul_sum]
      _ = 2 * ∑ i, ∑ j, x i * x j := by simp [Finset.mul_sum]
      _ = 2 * (∑ i, x i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  ring

theorem adjEntry_nonneg (i j : V) : 0 ≤ adjEntry G i j := by
  unfold adjEntry; split_ifs <;> norm_num

theorem adjEntry_le_one (i j : V) : adjEntry G i j ≤ 1 := by
  unfold adjEntry; split_ifs <;> norm_num

theorem lap_quadratic_form_le_card (x : V → ℝ) :
    x ⬝ᵥ (lap G ℝ *ᵥ x) ≤ (Fintype.card V : ℝ) * ∑ i, (x i) ^ 2 := by
  rw [lap_quadratic_form]
  have hstep : ∑ p : V × V, adjEntry G p.1 p.2 * (x p.1 - x p.2) ^ 2 ≤
      ∑ p : V × V, (x p.1 - x p.2) ^ 2 := by
    apply Finset.sum_le_sum
    intro p _
    have hle := adjEntry_le_one G p.1 p.2
    have hnn : 0 ≤ (x p.1 - x p.2) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right hle hnn
    simpa using this
  have hid := sum_sq_diff_identity x
  have hbound : (1 / 2 : ℝ) * ∑ p : V × V, (x p.1 - x p.2) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ i, (x i) ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg (∑ i, x i)]
  calc (1 / 2 : ℝ) * ∑ p : V × V, adjEntry G p.1 p.2 * (x p.1 - x p.2) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ p : V × V, (x p.1 - x p.2) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hstep (by norm_num : (0:ℝ) ≤ 1/2)]
    _ ≤ _ := hbound

theorem lap_eigenvalue_le_card {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (lap G ℝ)) μ) :
    μ ≤ (Fintype.card V : ℝ) := by
  let Lend : Module.End ℝ (V → ℝ) := Matrix.mulVecLin (lap G ℝ)
  have hfun : (Matrix.toLin' (lap G ℝ) : Module.End ℝ (V → ℝ)) = Lend := by
    simp [Lend, Matrix.toLin'_apply']
  have hμ' : Lend.HasEigenvalue μ := hfun ▸ hμ
  obtain ⟨x, hxmem, hxne⟩ := hμ'.exists_hasEigenvector
  have hxeq' : Lend x = μ • x :=
    (show Lend.HasEigenvector μ x from ⟨hxmem, hxne⟩).apply_eq_smul
  have hxeq : (lap G ℝ) *ᵥ x = μ • x := by
    simpa [Lend, Matrix.mulVecLin_apply] using hxeq'
  have hxx : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by
    simp [dotProduct, pow_two]
  have hpos : 0 < ∑ i, (x i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
    have hmem : i ∈ Finset.univ := Finset.mem_univ i
    have hnn : ∀ j, 0 ≤ (x j) ^ 2 := fun j => sq_nonneg _
    exact Finset.sum_pos' (fun j _ => hnn j) ⟨i, hmem, sq_pos_of_ne_zero hi⟩
  have hcalc : μ * (∑ i, (x i) ^ 2) ≤ (Fintype.card V : ℝ) * ∑ i, (x i) ^ 2 := by
    have h1 : μ * (∑ i, (x i) ^ 2) = x ⬝ᵥ (lap G ℝ *ᵥ x) := by
      rw [hxeq, dotProduct_smul, hxx, smul_eq_mul]
    rw [h1]
    exact lap_quadratic_form_le_card G x
  exact le_of_mul_le_mul_right hcalc hpos

theorem eigenvalues_le_card (i : V) :
    (lap_isHermitian G).eigenvalues i ≤ (Fintype.card V : ℝ) := by
  apply lap_eigenvalue_le_card G
  refine Module.End.HasEigenvalue.of_mem_spectrum ?_
  rw [Matrix.spectrum_toLin']
  exact (lap_isHermitian G).eigenvalues_mem_spectrum_real i

theorem algConnectivity_le_card [Nonempty V] (h2 : 2 ≤ Fintype.card V) :
    algConnectivity G ≤ (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  let idx : Fin n := ⟨n - 2, by omega⟩
  have hidx_ac : algConnectivity G = (lap_isHermitian G).eigenvalues₀ idx := by
    unfold algConnectivity
    rw [dif_pos h2]
  rw [hidx_ac]
  
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : (lap_isHermitian G).eigenvalues₀ idx =
      (lap_isHermitian G).eigenvalues (e idx) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hev]
  exact eigenvalues_le_card G (e idx)

theorem algConnectivity_le_two_maxDeg [Nonempty V] (h2 : 2 ≤ Fintype.card V) :
    algConnectivity G ≤ 2 * (maxDeg G : ℝ) := by
  classical
  let n := Fintype.card V
  let idx : Fin n := ⟨n - 2, by omega⟩
  have hidx_ac : algConnectivity G = (lap_isHermitian G).eigenvalues₀ idx := by
    unfold algConnectivity
    rw [dif_pos h2]
  rw [hidx_ac]
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : (lap_isHermitian G).eigenvalues₀ idx =
      (lap_isHermitian G).eigenvalues (e idx) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hev]
  exact eigenvalues_le_two_maxDeg G (e idx)

theorem two_edges_div_card_le_eigenvalues₀_zero [Nonempty V] :
    (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ≤
      (lap_isHermitian G).eigenvalues₀ 0 := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
  have hsum : (∑ i, (lap_isHermitian G).eigenvalues i) =
      2 * (G.edgeFinset.card : ℝ) := by
    have h := lap_sum_eigenvalues_eq_two_edges G
    simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using h
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hmax : ∀ i : V, (lap_isHermitian G).eigenvalues i ≤
      (lap_isHermitian G).eigenvalues₀ 0 := by
    intro i
    have h1 : (lap_isHermitian G).eigenvalues i =
        (lap_isHermitian G).eigenvalues₀ (e.symm i) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [h1]
    haveI : NeZero (Fintype.card V) := ⟨by omega⟩
    exact (lap_isHermitian G).eigenvalues₀_antitone (Fin.zero_le (e.symm i))
  have hsum_le : (∑ i, (lap_isHermitian G).eigenvalues i) ≤
      (Fintype.card V : ℝ) * (lap_isHermitian G).eigenvalues₀ 0 := by
    calc (∑ i, (lap_isHermitian G).eigenvalues i)
        ≤ ∑ _i : V, (lap_isHermitian G).eigenvalues₀ 0 :=
          Finset.sum_le_sum (fun i _ => hmax i)
      _ = (Fintype.card V : ℝ) * (lap_isHermitian G).eigenvalues₀ 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  calc (∑ i, (lap_isHermitian G).eigenvalues i) / (Fintype.card V : ℝ)
      ≤ ((Fintype.card V : ℝ) * (lap_isHermitian G).eigenvalues₀ 0) /
          (Fintype.card V : ℝ) := by gcongr
    _ = (lap_isHermitian G).eigenvalues₀ 0 := by field_simp

theorem algConnectivity_le_max_eigenvalue [Nonempty V]
    (h2 : 2 ≤ Fintype.card V) :
    algConnectivity G ≤ (lap_isHermitian G).eigenvalues₀ 0 := by
  classical
  let n := Fintype.card V
  let idx : Fin n := ⟨n - 2, by omega⟩
  have hidx_ac : algConnectivity G = (lap_isHermitian G).eigenvalues₀ idx := by
    unfold algConnectivity
    rw [dif_pos h2]
  rw [hidx_ac]
  haveI : NeZero n := ⟨by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    show n ≠ 0
    simp only [n]
    omega⟩
  exact (lap_isHermitian G).eigenvalues₀_antitone (Fin.zero_le idx)

end LapSurvey

namespace LapSurvey

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]

theorem connected_graph_algebraic_connectivity_interval
    (hcard : 2 ≤ Fintype.card V) (hconnected : G.Connected) :
    0 < algConnectivity G ∧
      algConnectivity G ≤ min (Fintype.card V : ℝ) (2 * (maxDeg G : ℝ)) := by
  constructor
  · exact (algConnectivity_pos_iff_connected G hcard).2 hconnected
  · exact le_min (algConnectivity_le_card G hcard)
      (algConnectivity_le_two_maxDeg G hcard)

end LapSurvey
