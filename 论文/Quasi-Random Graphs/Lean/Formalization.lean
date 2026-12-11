import Mathlib

namespace Source_001

theorem hf_n0003 (G : Type) [Fintype G] [DecidableEq G]
    (V : Finset G) (edge : G → G → Prop)
    (eGraph eInside eComplement eCross : ℕ)
    (hpartition : eGraph = eInside + eComplement + eCross) :
    eCross = eGraph - eInside - eComplement := by
  omega

end Source_001

namespace Source_007

def hf_n0025 (n r : Nat) (adj : Fin n → Fin n → Bool) (a : Fin r → Fin n) (ε : Fin r → Bool) : Nat :=
  (Finset.univ.filter fun x : Fin n => x ∉ Finset.univ.image a ∧ ∀ j : Fin r, adj x (a j) = ε j).card

end Source_007

namespace Source_008

def hf_n0028 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun v w => if G.Adj v w then 1 else 0

end Source_008

namespace Source_009

def hf_n0029 (degree : (n : ℕ) → Fin n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) ≤ ε * (n : ℝ) ^ 2

end Source_009

namespace PaperExtension

def node_n0028_adjacencyMatrix
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] :
    Matrix Vertex Vertex ℝ :=
  fun u v => if graph.Adj u v then 1 else 0

theorem node_n0028_adjacencyMatrix_symmetric
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (u v : Vertex) :
    node_n0028_adjacencyMatrix graph u v =
      node_n0028_adjacencyMatrix graph v u := by
  by_cases h : graph.Adj u v
  · simp [node_n0028_adjacencyMatrix, h, h.symm]
  · have h' : ¬ graph.Adj v u := by
      intro hv
      exact h hv.symm
    simp [node_n0028_adjacencyMatrix, h, h']

end PaperExtension

namespace PaperProgress

theorem adjacencyMatrix_diagonal_zero
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (vertex : Vertex) :
    PaperExtension.node_n0028_adjacencyMatrix graph vertex vertex = 0 := by
  simp [PaperExtension.node_n0028_adjacencyMatrix, graph.irrefl]

end PaperProgress

namespace PaperProgress

def inducedEdgeCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (vertices : Finset Vertex) : ℕ :=
  (graph.edgeFinset.filter fun edge => edge.toFinset ⊆ vertices).card

def crossEdgeCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (vertices : Finset Vertex) : ℕ :=
  (graph.edgeFinset.filter fun edge =>
    ¬ edge.toFinset ⊆ vertices ∧ ¬ edge.toFinset ⊆ verticesᶜ).card

theorem crossEdgeCount_partition
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (vertices : Finset Vertex) :
    graph.edgeFinset.card =
      inducedEdgeCount graph vertices +
      inducedEdgeCount graph verticesᶜ +
      crossEdgeCount graph vertices := by
  classical
  let inside : Sym2 Vertex → Prop := fun edge => edge.toFinset ⊆ vertices
  let outside : Sym2 Vertex → Prop := fun edge => edge.toFinset ⊆ verticesᶜ
  have hdisjoint (edge : Sym2 Vertex) (hout : outside edge) : ¬ inside edge := by
    intro hin
    have hempty : edge.toFinset = ∅ := by
      apply Finset.subset_empty.mp
      intro vertex hv
      exact False.elim ((Finset.mem_compl.mp (hout hv)) (hin hv))
    exact (Sym2.toFinset_ne_empty edge) hempty
  have houtside :
      (graph.edgeFinset.filter outside).card =
        (graph.edgeFinset.filter fun edge => ¬ inside edge ∧ outside edge).card := by
    congr 1
    ext edge
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, ho⟩
      exact ⟨he, hdisjoint edge ho, ho⟩
    · rintro ⟨he, _, ho⟩
      exact ⟨he, ho⟩
  have hfirst := Finset.card_filter_add_card_filter_not (s := graph.edgeFinset) inside
  have hsecond := Finset.card_filter_add_card_filter_not
    (s := graph.edgeFinset.filter fun edge => ¬ inside edge) outside
  simp only [Finset.filter_filter] at hsecond
  change (graph.edgeFinset.filter fun edge => ¬ inside edge ∧ outside edge).card +
      (graph.edgeFinset.filter fun edge => ¬ inside edge ∧ ¬ outside edge).card =
      (graph.edgeFinset.filter fun edge => ¬ inside edge).card at hsecond
  change (graph.edgeFinset.filter inside).card +
      (graph.edgeFinset.filter fun edge => ¬ inside edge).card =
      graph.edgeFinset.card at hfirst
  change graph.edgeFinset.card =
      (graph.edgeFinset.filter inside).card +
      (graph.edgeFinset.filter outside).card +
      (graph.edgeFinset.filter fun edge => ¬ inside edge ∧ ¬ outside edge).card
  omega

theorem crossEdgeCount_eq_sub
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (vertices : Finset Vertex) :
    crossEdgeCount graph vertices =
      graph.edgeFinset.card - inducedEdgeCount graph vertices -
        inducedEdgeCount graph verticesᶜ := by
  have h := crossEdgeCount_partition graph vertices
  omega

end PaperProgress

namespace PaperProgress

theorem crossEdgeCount_complement_symmetric
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (vertices : Finset Vertex) :
    crossEdgeCount graph verticesᶜ = crossEdgeCount graph vertices := by
  classical
  unfold crossEdgeCount
  simp only [compl_compl]
  congr 1
  ext edge
  simp only [Finset.mem_filter]
  tauto

end PaperProgress

namespace PaperProgress

theorem exactHalfRegular_implies_asymptoticallyRegular
    (degree : (n : ℕ) → Fin n → ℝ)
    (hexact : ∀ n v, degree n v = (n : ℝ) / 2) :
    Source_009.hf_n0029 degree := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp [hexact]
  positivity

theorem boundedDegreeError_implies_asymptoticallyRegular
    (degree : (n : ℕ) → Fin n → ℝ) (constant : ℝ)
    (hbound : ∀ n v, |degree n v - (n : ℝ) / 2| ≤ constant) :
    Source_009.hf_n0029 degree := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (constant / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hCN : constant ≤ ε * (N : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hN
    linarith
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hC : constant ≤ ε * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hnN (le_of_lt hε)
    linarith
  have hsum :
      (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) ≤
        (n : ℝ) * constant := by
    calc
      _ ≤ ∑ _v : Fin n, constant := by
        apply Finset.sum_le_sum
        intro v hv
        exact hbound n v
      _ = (n : ℝ) * constant := by simp
  have hmul := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg n)
  nlinarith

end PaperProgress

namespace PaperProgress

theorem sublinearDegreeError_implies_asymptoticallyRegular
    (degree : (n : ℕ) → Fin n → ℝ)
    (hpointwise : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ n ≥ N, ∀ v : Fin n,
        |degree n v - (n : ℝ) / 2| ≤ ε * (n : ℝ)) :
    Source_009.hf_n0029 degree := by
  intro ε hε
  obtain ⟨N, hN⟩ := hpointwise ε hε
  refine ⟨N, ?_⟩
  intro n hn
  calc
    (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) ≤
        ∑ _v : Fin n, ε * (n : ℝ) := by
          apply Finset.sum_le_sum
          intro v hv
          exact hN n hn v
    _ = ε * (n : ℝ) ^ 2 := by simp; ring

end PaperProgress

namespace PaperProgress

def VanishingExceptionalVertexFraction
    (degree : (n : ℕ) → Fin n → ℝ) : Prop :=
  ∀ threshold : ℝ, 0 < threshold →
    ∀ fraction : ℝ, 0 < fraction →
      ∃ N : ℕ, ∀ n ≥ N,
        ((Finset.univ.filter fun v : Fin n =>
          threshold * (n : ℝ) < |degree n v - (n : ℝ) / 2|).card : ℝ) ≤
            fraction * (n : ℝ)

theorem asymptoticallyRegular_implies_few_exceptional_vertices
    (degree : (n : ℕ) → Fin n → ℝ)
    (hregular : Source_009.hf_n0029 degree) :
    VanishingExceptionalVertexFraction degree := by
  intro threshold hthreshold fraction hfraction
  obtain ⟨N, hN⟩ := hregular (threshold * fraction)
    (mul_pos hthreshold hfraction)
  refine ⟨N + 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := by omega
  have hnposNat : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposNat
  let exceptional : Finset (Fin n) :=
    Finset.univ.filter fun v =>
      threshold * (n : ℝ) < |degree n v - (n : ℝ) / 2|
  have hlower :
      (exceptional.card : ℝ) * (threshold * (n : ℝ)) ≤
        ∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2| := by
    calc
      _ = ∑ _v ∈ exceptional, threshold * (n : ℝ) := by simp
      _ ≤ ∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2| := by
        apply Finset.sum_le_sum
        intro v hv
        exact le_of_lt (Finset.mem_filter.mp hv).2
  have hsubset :
      (∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2|) ≤
        ∑ v : Fin n, |degree n v - (n : ℝ) / 2| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _)
    intro v hv hnot
    exact abs_nonneg _
  have htotal := hN n hnN
  have hproduct :
      (exceptional.card : ℝ) * (threshold * (n : ℝ)) ≤
        (fraction * (n : ℝ)) * (threshold * (n : ℝ)) := by
    calc
      _ ≤ ∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2| := hlower
      _ ≤ ∑ v : Fin n, |degree n v - (n : ℝ) / 2| := hsubset
      _ ≤ threshold * fraction * (n : ℝ) ^ 2 := htotal
      _ = (fraction * (n : ℝ)) * (threshold * (n : ℝ)) := by ring
  exact le_of_mul_le_mul_right hproduct (mul_pos hthreshold hnpos)

end PaperProgress

namespace PaperProgress

theorem few_exceptional_vertices_implies_asymptoticallyRegular
    (degree : (n : ℕ) → Fin n → ℝ)
    (hbounded : ∀ n v,
      |degree n v - (n : ℝ) / 2| ≤ (n : ℝ))
    (hfew : VanishingExceptionalVertexFraction degree) :
    Source_009.hf_n0029 degree := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := hfew (ε / 2) hhalf (ε / 2) hhalf
  refine ⟨N, ?_⟩
  intro n hn
  let exceptional : Finset (Fin n) :=
    Finset.univ.filter fun v =>
      (ε / 2) * (n : ℝ) < |degree n v - (n : ℝ) / 2|
  let ordinary : Finset (Fin n) :=
    Finset.univ.filter fun v =>
      ¬ (ε / 2) * (n : ℝ) < |degree n v - (n : ℝ) / 2|
  have hcount : (exceptional.card : ℝ) ≤
      (ε / 2) * (n : ℝ) := hN n hn
  have hsplit :
      (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) =
        (∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2|) +
          (∑ v ∈ ordinary, |degree n v - (n : ℝ) / 2|) := by
    simpa [exceptional, ordinary] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : Fin n =>
          (ε / 2) * (n : ℝ) < |degree n v - (n : ℝ) / 2|)
        (fun v => |degree n v - (n : ℝ) / 2|)).symm
  have hbad :
      (∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2|) ≤
        (exceptional.card : ℝ) * (n : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ exceptional, (n : ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        exact hbounded n v
      _ = (exceptional.card : ℝ) * (n : ℝ) := by simp
  have hgood :
      (∑ v ∈ ordinary, |degree n v - (n : ℝ) / 2|) ≤
        (ordinary.card : ℝ) * ((ε / 2) * (n : ℝ)) := by
    calc
      _ ≤ ∑ _v ∈ ordinary, (ε / 2) * (n : ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        exact le_of_not_gt (Finset.mem_filter.mp hv).2
      _ = (ordinary.card : ℝ) * ((ε / 2) * (n : ℝ)) := by simp
  have hgoodCard : (ordinary.card : ℝ) ≤ (n : ℝ) := by
    have hnat : ordinary.card ≤ n := by
      calc
        ordinary.card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp
    exact_mod_cast hnat
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hgoodTerm : 0 ≤ (ε / 2) * (n : ℝ) :=
    mul_nonneg (le_of_lt hhalf) hnnonneg
  calc
    (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) =
        (∑ v ∈ exceptional, |degree n v - (n : ℝ) / 2|) +
          (∑ v ∈ ordinary, |degree n v - (n : ℝ) / 2|) := hsplit
    _ ≤ (exceptional.card : ℝ) * (n : ℝ) +
          (ordinary.card : ℝ) * ((ε / 2) * (n : ℝ)) :=
            add_le_add hbad hgood
    _ ≤ ((ε / 2) * (n : ℝ)) * (n : ℝ) +
          (n : ℝ) * ((ε / 2) * (n : ℝ)) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right hcount hnnonneg)
              (mul_le_mul_of_nonneg_right hgoodCard hgoodTerm)
    _ = ε * (n : ℝ) ^ 2 := by ring

end PaperProgress

namespace PaperProgress

theorem asymptoticallyRegular_iff_few_exceptional_vertices
    (degree : (n : ℕ) → Fin n → ℝ)
    (hbounded : ∀ n v,
      |degree n v - (n : ℝ) / 2| ≤ (n : ℝ)) :
    Source_009.hf_n0029 degree ↔
      VanishingExceptionalVertexFraction degree := by
  constructor
  · exact asymptoticallyRegular_implies_few_exceptional_vertices degree
  · exact few_exceptional_vertices_implies_asymptoticallyRegular degree hbounded

end PaperProgress

namespace PaperProgress

noncomputable def graphDegree
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) (vertex : Fin n) : ℝ := by
  classical
  exact ((graphs n).degree vertex : ℝ)

theorem graphDegree_deviation_le_order
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) (vertex : Fin n) :
    |graphDegree graphs n vertex - (n : ℝ) / 2| ≤ (n : ℝ) := by
  classical
  have hdegree : (graphs n).degree vertex < n := by
    classical
    simpa using (graphs n).degree_lt_card_verts vertex
  have hnonnegative : 0 ≤ graphDegree graphs n vertex := by
    unfold graphDegree
    exact Nat.cast_nonneg _
  have hupper : graphDegree graphs n vertex ≤ (n : ℝ) := by
    unfold graphDegree
    exact_mod_cast (le_of_lt hdegree)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply abs_le.mpr
  constructor <;> nlinarith

theorem graphFamily_almostRegular_iff_few_exceptional_vertices
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    Source_009.hf_n0029 (graphDegree graphs) ↔
      VanishingExceptionalVertexFraction (graphDegree graphs) := by
  apply asymptoticallyRegular_iff_few_exceptional_vertices
  intro n vertex
  exact graphDegree_deviation_le_order graphs n vertex

end PaperProgress

namespace PaperProgress

theorem graphFamily_bounded_degree_error_has_few_exceptional_vertices
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (constant : ℝ)
    (hbound : ∀ n vertex,
      |graphDegree graphs n vertex - (n : ℝ) / 2| ≤ constant) :
    VanishingExceptionalVertexFraction (graphDegree graphs) := by
  apply (graphFamily_almostRegular_iff_few_exceptional_vertices graphs).mp
  exact boundedDegreeError_implies_asymptoticallyRegular
    (graphDegree graphs) constant hbound

end PaperProgress

namespace PaperProgress

theorem inducedEdgeCount_empty
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    inducedEdgeCount graph ∅ = 0 := by
  simp [inducedEdgeCount, Sym2.toFinset_ne_empty]

theorem inducedEdgeCount_univ
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    inducedEdgeCount graph Finset.univ = graph.edgeFinset.card := by
  simp [inducedEdgeCount]

theorem crossEdgeCount_empty
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    crossEdgeCount graph ∅ = 0 := by
  simpa using crossEdgeCount_complement_symmetric graph (Finset.univ : Finset Vertex)
    |>.trans (by simp [crossEdgeCount])

theorem crossEdgeCount_univ
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    crossEdgeCount graph Finset.univ = 0 := by
  simp [crossEdgeCount]

theorem inducedEdgeCount_mono
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    {S T : Finset Vertex} (hST : S ⊆ T) :
    inducedEdgeCount graph S ≤ inducedEdgeCount graph T := by
  unfold inducedEdgeCount
  apply Finset.card_le_card
  intro edge hedge
  simp only [Finset.mem_filter] at hedge ⊢
  exact ⟨hedge.1, Finset.Subset.trans hedge.2 hST⟩

theorem inducedEdgeCount_le_total
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    inducedEdgeCount graph S ≤ graph.edgeFinset.card := by
  classical
  rw [← inducedEdgeCount_univ graph]
  exact inducedEdgeCount_mono graph (Finset.subset_univ S)

theorem crossEdgeCount_le_total
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    crossEdgeCount graph S ≤ graph.edgeFinset.card := by
  unfold crossEdgeCount
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem inducedEdgeCount_add_complement_le_total
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    inducedEdgeCount graph S + inducedEdgeCount graph Sᶜ ≤
      graph.edgeFinset.card := by
  have h := crossEdgeCount_partition graph S
  omega

end PaperProgress

namespace PaperProgress

theorem adjacencyMatrix_apply_eq_one_iff
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (u v : Vertex) :
    PaperExtension.node_n0028_adjacencyMatrix graph u v = 1 ↔ graph.Adj u v := by
  by_cases h : graph.Adj u v <;>
    simp [PaperExtension.node_n0028_adjacencyMatrix, h]

theorem adjacencyMatrix_apply_eq_zero_iff
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (u v : Vertex) :
    PaperExtension.node_n0028_adjacencyMatrix graph u v = 0 ↔ ¬ graph.Adj u v := by
  by_cases h : graph.Adj u v <;>
    simp [PaperExtension.node_n0028_adjacencyMatrix, h]

theorem adjacencyMatrix_apply_nonneg
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (u v : Vertex) :
    0 ≤ PaperExtension.node_n0028_adjacencyMatrix graph u v := by
  by_cases h : graph.Adj u v <;>
    simp [PaperExtension.node_n0028_adjacencyMatrix, h]

theorem adjacencyMatrix_apply_le_one
    {Vertex : Type*} (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (u v : Vertex) :
    PaperExtension.node_n0028_adjacencyMatrix graph u v ≤ 1 := by
  by_cases h : graph.Adj u v <;>
    simp [PaperExtension.node_n0028_adjacencyMatrix, h]

def commonNeighborCount
    {Vertex : Type*} [Fintype Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) : ℕ :=
  (Finset.univ.filter fun w => graph.Adj u w ∧ graph.Adj v w).card

theorem commonNeighborCount_symmetric
    {Vertex : Type*} [Fintype Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) :
    commonNeighborCount graph u v = commonNeighborCount graph v u := by
  unfold commonNeighborCount
  congr 1
  ext w
  simp only [Finset.mem_filter]
  tauto

theorem commonNeighborCount_le_order
    {Vertex : Type*} [Fintype Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) :
    commonNeighborCount graph u v ≤ Fintype.card Vertex := by
  unfold commonNeighborCount
  simpa using Finset.card_le_card
    (Finset.filter_subset (fun w => graph.Adj u w ∧ graph.Adj v w) Finset.univ)

end PaperProgress

namespace PaperProgress

theorem adjacencyMatrix_square_entry
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) :
    (PaperExtension.node_n0028_adjacencyMatrix graph *
      PaperExtension.node_n0028_adjacencyMatrix graph) u v =
      (commonNeighborCount graph u v : ℝ) := by
  classical
  simp only [Matrix.mul_apply, commonNeighborCount]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases huw : graph.Adj u w
  · by_cases hvw : graph.Adj v w
    · simp [PaperExtension.node_n0028_adjacencyMatrix, huw, hvw, hvw.symm]
    · have hwv : ¬ graph.Adj w v := by
        intro h
        exact hvw h.symm
      simp [PaperExtension.node_n0028_adjacencyMatrix, huw, hvw, hwv]
  · simp [PaperExtension.node_n0028_adjacencyMatrix, huw]

end PaperProgress

namespace PaperProgress

theorem commonNeighborCount_diagonal_eq_degree
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u : Vertex) :
    commonNeighborCount graph u u = graph.degree u := by
  classical
  simp [commonNeighborCount, SimpleGraph.degree,
    SimpleGraph.neighborFinset_eq_filter]

theorem commonNeighborCount_le_degree_left
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) :
    commonNeighborCount graph u v ≤ graph.degree u := by
  rw [← commonNeighborCount_diagonal_eq_degree graph u]
  unfold commonNeighborCount
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.1, hw.2.1⟩

theorem commonNeighborCount_le_degree_right
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) :
    commonNeighborCount graph u v ≤ graph.degree v := by
  rw [commonNeighborCount_symmetric graph u v]
  exact commonNeighborCount_le_degree_left graph v u

theorem adjacencyMatrix_square_diagonal
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u : Vertex) :
    (PaperExtension.node_n0028_adjacencyMatrix graph *
      PaperExtension.node_n0028_adjacencyMatrix graph) u u =
      (graph.degree u : ℝ) := by
  rw [adjacencyMatrix_square_entry, commonNeighborCount_diagonal_eq_degree]

theorem adjacencyMatrix_square_diagonal_sum
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (∑ u : Vertex,
      (PaperExtension.node_n0028_adjacencyMatrix graph *
        PaperExtension.node_n0028_adjacencyMatrix graph) u u) =
        2 * (graph.edgeFinset.card : ℝ) := by
  simp_rw [adjacencyMatrix_square_diagonal]
  have h := graph.sum_degrees_eq_twice_card_edges
  exact_mod_cast h

end PaperProgress

namespace PaperProgress

theorem adjacencyMatrix_row_sum_eq_degree
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u : Vertex) :
    (∑ v : Vertex, PaperExtension.node_n0028_adjacencyMatrix graph u v) =
      (graph.degree u : ℝ) := by
  classical
  change (∑ v : Vertex, if graph.Adj u v then (1 : ℝ) else 0) = (graph.degree u : ℝ)
  rw [Finset.sum_boole]
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

theorem adjacencyMatrix_total_sum_eq_twice_edges
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (∑ u : Vertex, ∑ v : Vertex,
      PaperExtension.node_n0028_adjacencyMatrix graph u v) =
      2 * (graph.edgeFinset.card : ℝ) := by
  simp_rw [adjacencyMatrix_row_sum_eq_degree]
  exact_mod_cast graph.sum_degrees_eq_twice_card_edges

def adjacencyMatrixFourthTrace
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℝ :=
  let A := PaperExtension.node_n0028_adjacencyMatrix graph
  ∑ u : Vertex, ((A * A) * (A * A)) u u

theorem adjacencyMatrixFourthTrace_eq_commonNeighbor_squares
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    adjacencyMatrixFourthTrace graph =
      ∑ u : Vertex, ∑ v : Vertex,
        (commonNeighborCount graph u v : ℝ) ^ 2 := by
  dsimp only [adjacencyMatrixFourthTrace]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro v hv
  change (PaperExtension.node_n0028_adjacencyMatrix graph *
      PaperExtension.node_n0028_adjacencyMatrix graph) u v *
    (PaperExtension.node_n0028_adjacencyMatrix graph *
      PaperExtension.node_n0028_adjacencyMatrix graph) v u = _
  rw [adjacencyMatrix_square_entry, adjacencyMatrix_square_entry]
  rw [commonNeighborCount_symmetric graph v u]
  ring

theorem adjacencyMatrixFourthTrace_nonneg
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    0 ≤ adjacencyMatrixFourthTrace graph := by
  rw [adjacencyMatrixFourthTrace_eq_commonNeighbor_squares]
  apply Finset.sum_nonneg
  intro u hu
  apply Finset.sum_nonneg
  intro v hv
  positivity

end PaperProgress

namespace PaperProgress

noncomputable def twoStepWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℕ :=
  ∑ u : Vertex, ∑ v : Vertex, commonNeighborCount graph u v

noncomputable def closedFourWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℕ :=
  ∑ u : Vertex, ∑ v : Vertex, (commonNeighborCount graph u v) ^ 2

noncomputable def distinctNeighborPairWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℕ :=
  ∑ u : Vertex, ∑ v : Vertex,
    commonNeighborCount graph u v * (commonNeighborCount graph u v - 1)

theorem nat_square_eq_ordered_pairs_add_self (m : ℕ) :
    m ^ 2 = m * (m - 1) + m := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_right]
    ring

theorem closedFourWalkCount_eq_distinctNeighborPair_add_twoStep
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    closedFourWalkCount graph =
      distinctNeighborPairWalkCount graph + twoStepWalkCount graph := by
  unfold closedFourWalkCount distinctNeighborPairWalkCount twoStepWalkCount
  simp_rw [nat_square_eq_ordered_pairs_add_self, ← Finset.sum_add_distrib]

theorem twoStepWalkCount_le_card_cubed
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    twoStepWalkCount graph ≤ (Fintype.card Vertex) ^ 3 := by
  unfold twoStepWalkCount
  calc
    (∑ u : Vertex, ∑ v : Vertex, commonNeighborCount graph u v) ≤
        ∑ _u : Vertex, ∑ _v : Vertex, Fintype.card Vertex := by
          apply Finset.sum_le_sum
          intro u hu
          apply Finset.sum_le_sum
          intro v hv
          exact commonNeighborCount_le_order graph u v
    _ = (Fintype.card Vertex) ^ 3 := by simp; ring

theorem closedFourWalkCount_le_card_fourth
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    closedFourWalkCount graph ≤ (Fintype.card Vertex) ^ 4 := by
  unfold closedFourWalkCount
  calc
    (∑ u : Vertex, ∑ v : Vertex,
      (commonNeighborCount graph u v) ^ 2) ≤
        ∑ _u : Vertex, ∑ _v : Vertex,
          (Fintype.card Vertex) ^ 2 := by
            apply Finset.sum_le_sum
            intro u hu
            apply Finset.sum_le_sum
            intro v hv
            exact Nat.pow_le_pow_left (commonNeighborCount_le_order graph u v) 2
    _ = (Fintype.card Vertex) ^ 4 := by simp; ring

theorem distinctNeighborPairWalkCount_le_closedFourWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    distinctNeighborPairWalkCount graph ≤ closedFourWalkCount graph := by
  rw [closedFourWalkCount_eq_distinctNeighborPair_add_twoStep]
  omega

end PaperProgress

namespace PaperProgress

noncomputable def orientedFourCycleCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℕ :=
  ∑ u : Vertex, ∑ v : Vertex,
    if u = v then 0 else
      commonNeighborCount graph u v * (commonNeighborCount graph u v - 1)

noncomputable def diagonalFourWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℕ :=
  ∑ u : Vertex, graph.degree u * (graph.degree u - 1)

theorem distinctNeighborPairWalkCount_eq_orientedCycle_add_diagonal
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    distinctNeighborPairWalkCount graph =
      orientedFourCycleCount graph + diagonalFourWalkCount graph := by
  classical
  unfold distinctNeighborPairWalkCount orientedFourCycleCount diagonalFourWalkCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  let f : Vertex → ℕ := fun v =>
    commonNeighborCount graph u v * (commonNeighborCount graph u v - 1)
  change (∑ v : Vertex, f v) =
      (∑ v : Vertex, if u = v then 0 else f v) +
        graph.degree u * (graph.degree u - 1)
  rw [← commonNeighborCount_diagonal_eq_degree graph u]
  change (∑ v : Vertex, f v) =
      (∑ v : Vertex, if u = v then 0 else f v) + f u
  calc
    (∑ v : Vertex, f v) =
        (∑ v : Vertex,
          ((if u = v then 0 else f v) + (if u = v then f v else 0))) := by
            apply Finset.sum_congr rfl
            intro v hv
            by_cases h : u = v <;> simp [h]
    _ = (∑ v : Vertex, if u = v then 0 else f v) +
          (∑ v : Vertex, if u = v then f v else 0) :=
            Finset.sum_add_distrib
    _ = (∑ v : Vertex, if u = v then 0 else f v) + f u := by
          simp

theorem closedFourWalkCount_eq_cycles_add_degenerate
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    closedFourWalkCount graph =
      orientedFourCycleCount graph + diagonalFourWalkCount graph +
        twoStepWalkCount graph := by
  rw [closedFourWalkCount_eq_distinctNeighborPair_add_twoStep,
    distinctNeighborPairWalkCount_eq_orientedCycle_add_diagonal]

end PaperProgress

namespace PaperProgress

theorem diagonalFourWalkCount_le_card_cubed
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    diagonalFourWalkCount graph ≤ (Fintype.card Vertex) ^ 3 := by
  unfold diagonalFourWalkCount
  calc
    (∑ u : Vertex, graph.degree u * (graph.degree u - 1)) ≤
        ∑ _u : Vertex, (Fintype.card Vertex) ^ 2 := by
          apply Finset.sum_le_sum
          intro u hu
          have hdegree : graph.degree u ≤ Fintype.card Vertex :=
            le_of_lt (graph.degree_lt_card_verts u)
          have hpred : graph.degree u - 1 ≤ Fintype.card Vertex :=
            (Nat.sub_le _ _).trans hdegree
          simpa [pow_two] using Nat.mul_le_mul hdegree hpred
    _ = (Fintype.card Vertex) ^ 3 := by simp; ring

theorem closedFourWalkCount_le_orientedCycles_add_error
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    closedFourWalkCount graph ≤
      orientedFourCycleCount graph + 2 * (Fintype.card Vertex) ^ 3 := by
  rw [closedFourWalkCount_eq_cycles_add_degenerate]
  have hdiag := diagonalFourWalkCount_le_card_cubed graph
  have htwo := twoStepWalkCount_le_card_cubed graph
  omega

theorem orientedFourCycleCount_le_closedWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    orientedFourCycleCount graph ≤ closedFourWalkCount graph := by
  rw [closedFourWalkCount_eq_cycles_add_degenerate]
  omega

theorem adjacencyMatrixFourthTrace_eq_closedFourWalkCount
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    adjacencyMatrixFourthTrace graph = (closedFourWalkCount graph : ℝ) := by
  rw [adjacencyMatrixFourthTrace_eq_commonNeighbor_squares]
  simp [closedFourWalkCount]

theorem adjacencyMatrixFourthTrace_cycle_error_bound
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    0 ≤ adjacencyMatrixFourthTrace graph -
      (orientedFourCycleCount graph : ℝ) ∧
    adjacencyMatrixFourthTrace graph -
      (orientedFourCycleCount graph : ℝ) ≤
        2 * (Fintype.card Vertex : ℝ) ^ 3 := by
  rw [adjacencyMatrixFourthTrace_eq_closedFourWalkCount]
  constructor
  · have h := orientedFourCycleCount_le_closedWalkCount graph
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · have h := closedFourWalkCount_le_orientedCycles_add_error graph
    have hreal : (closedFourWalkCount graph : ℝ) ≤
        (orientedFourCycleCount graph : ℝ) +
          2 * (Fintype.card Vertex : ℝ) ^ 3 := by
      exact_mod_cast h
    linarith

end PaperProgress

namespace PaperProgress

noncomputable def sequenceFourthTrace
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) : ℝ := by
  classical
  exact adjacencyMatrixFourthTrace (graphs n)

noncomputable def sequenceFourCycleCount
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) : ℕ := by
  classical
  exact orientedFourCycleCount (graphs n)

theorem fourthTrace_cycleDifference_subquartic
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |sequenceFourthTrace graphs n -
        (sequenceFourCycleCount graphs n : ℝ)| ≤
          ε * (n : ℝ) ^ 4 := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hnreal : (N : ℝ) ≤ n := by exact_mod_cast hn
  have htwo : (2 : ℝ) ≤ ε * (n : ℝ) := by
    have hNreal : (2 : ℝ) / ε < (N : ℝ) := hN
    have htwoN : (2 : ℝ) < ε * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hNreal
    have hmul := mul_le_mul_of_nonneg_left hnreal (le_of_lt hε)
    linarith
  have herr := adjacencyMatrixFourthTrace_cycle_error_bound (graphs n)
  change 0 ≤ sequenceFourthTrace graphs n -
      (sequenceFourCycleCount graphs n : ℝ) ∧
    sequenceFourthTrace graphs n -
      (sequenceFourCycleCount graphs n : ℝ) ≤
        2 * (Fintype.card (Fin n) : ℝ) ^ 3 at herr
  rw [abs_of_nonneg herr.1]
  calc
    sequenceFourthTrace graphs n -
        (sequenceFourCycleCount graphs n : ℝ) ≤
      2 * (Fintype.card (Fin n) : ℝ) ^ 3 := herr.2
    _ = 2 * (n : ℝ) ^ 3 := by simp
    _ ≤ (ε * (n : ℝ)) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = ε * (n : ℝ) ^ 4 := by ring

noncomputable def FourthCycleAsymptotic
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(sequenceFourCycleCount graphs n : ℝ) - (n : ℝ) ^ 4 / 16| ≤
      ε * (n : ℝ) ^ 4

noncomputable def FourthTraceAsymptotic
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |sequenceFourthTrace graphs n - (n : ℝ) ^ 4 / 16| ≤
      ε * (n : ℝ) ^ 4

theorem fourthCycleAsymptotic_iff_fourthTraceAsymptotic
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    FourthCycleAsymptotic graphs ↔ FourthTraceAsymptotic graphs := by
  classical
  constructor
  · intro hcycle ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨N₁, hN₁⟩ := hcycle (ε / 2) hhalf
    obtain ⟨N₂, hN₂⟩ := fourthTrace_cycleDifference_subquartic graphs
      (ε / 2) hhalf
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    have hc := hN₁ n (le_trans (Nat.le_max_left _ _) hn)
    have hd := hN₂ n (le_trans (Nat.le_max_right _ _) hn)
    calc
      |sequenceFourthTrace graphs n - (n : ℝ) ^ 4 / 16| =
          |(sequenceFourthTrace graphs n -
            (sequenceFourCycleCount graphs n : ℝ)) +
            ((sequenceFourCycleCount graphs n : ℝ) - (n : ℝ) ^ 4 / 16)| := by ring
      _ ≤ |sequenceFourthTrace graphs n -
            (sequenceFourCycleCount graphs n : ℝ)| +
          |(sequenceFourCycleCount graphs n : ℝ) -
            (n : ℝ) ^ 4 / 16| := abs_add_le _ _
      _ ≤ (ε / 2) * (n : ℝ) ^ 4 + (ε / 2) * (n : ℝ) ^ 4 :=
            add_le_add hd hc
      _ = ε * (n : ℝ) ^ 4 := by ring
  · intro htrace ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨N₁, hN₁⟩ := htrace (ε / 2) hhalf
    obtain ⟨N₂, hN₂⟩ := fourthTrace_cycleDifference_subquartic graphs
      (ε / 2) hhalf
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    have ht := hN₁ n (le_trans (Nat.le_max_left _ _) hn)
    have hd := hN₂ n (le_trans (Nat.le_max_right _ _) hn)
    calc
      |(sequenceFourCycleCount graphs n : ℝ) - (n : ℝ) ^ 4 / 16| =
          |((sequenceFourCycleCount graphs n : ℝ) -
            sequenceFourthTrace graphs n) +
            (sequenceFourthTrace graphs n - (n : ℝ) ^ 4 / 16)| := by ring
      _ ≤ |(sequenceFourCycleCount graphs n : ℝ) -
            sequenceFourthTrace graphs n| +
          |sequenceFourthTrace graphs n -
            (n : ℝ) ^ 4 / 16| := abs_add_le _ _
      _ ≤ (ε / 2) * (n : ℝ) ^ 4 + (ε / 2) * (n : ℝ) ^ 4 := by
            rw [abs_sub_comm (sequenceFourCycleCount graphs n : ℝ)]
            exact add_le_add hd ht
      _ = ε * (n : ℝ) ^ 4 := by ring

end PaperProgress

namespace PaperProgress

noncomputable def inducedEdgeDiscrepancy
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) : ℝ :=
  (inducedEdgeCount graph S : ℝ) - (S.card.choose 2 : ℝ) / 2

noncomputable def crossEdgeDiscrepancy
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) : ℝ :=
  (crossEdgeCount graph S : ℝ) -
    (S.card : ℝ) * (Sᶜ.card : ℝ) / 2

noncomputable def totalEdgeDiscrepancy
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] : ℝ :=
  (graph.edgeFinset.card : ℝ) -
    ((Fintype.card Vertex).choose 2 : ℝ) / 2

theorem choose_two_partition_real (a b : ℕ) :
    (((a + b).choose 2 : ℕ) : ℝ) =
      (a.choose 2 : ℝ) + (b.choose 2 : ℝ) + (a : ℝ) * (b : ℝ) := by
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  ring

theorem edgeDiscrepancy_partition
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    totalEdgeDiscrepancy graph =
      inducedEdgeDiscrepancy graph S +
      inducedEdgeDiscrepancy graph Sᶜ +
      crossEdgeDiscrepancy graph S := by
  classical
  have hcard := Finset.card_add_card_compl S
  have hchoose : ((Fintype.card Vertex).choose 2 : ℝ) =
      (S.card.choose 2 : ℝ) + (Sᶜ.card.choose 2 : ℝ) +
        (S.card : ℝ) * (Sᶜ.card : ℝ) := by
    rw [← hcard]
    exact choose_two_partition_real S.card Sᶜ.card
  have hpartition : (graph.edgeFinset.card : ℝ) =
      (inducedEdgeCount graph S : ℝ) +
      (inducedEdgeCount graph Sᶜ : ℝ) +
      (crossEdgeCount graph S : ℝ) := by
    exact_mod_cast crossEdgeCount_partition graph S
  unfold totalEdgeDiscrepancy inducedEdgeDiscrepancy crossEdgeDiscrepancy
  rw [hpartition, hchoose]
  ring

theorem crossEdgeDiscrepancy_eq_total_sub_inside
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    crossEdgeDiscrepancy graph S =
      totalEdgeDiscrepancy graph -
        inducedEdgeDiscrepancy graph S -
        inducedEdgeDiscrepancy graph Sᶜ := by
  have h := edgeDiscrepancy_partition graph S
  linarith

theorem crossEdgeDiscrepancy_abs_le
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    |crossEdgeDiscrepancy graph S| ≤
      |totalEdgeDiscrepancy graph| +
      |inducedEdgeDiscrepancy graph S| +
      |inducedEdgeDiscrepancy graph Sᶜ| := by
  rw [crossEdgeDiscrepancy_eq_total_sub_inside]
  calc
    |totalEdgeDiscrepancy graph - inducedEdgeDiscrepancy graph S -
        inducedEdgeDiscrepancy graph Sᶜ| ≤
      |totalEdgeDiscrepancy graph - inducedEdgeDiscrepancy graph S| +
        |inducedEdgeDiscrepancy graph Sᶜ| := abs_sub _ _
    _ ≤ |totalEdgeDiscrepancy graph| +
          |inducedEdgeDiscrepancy graph S| +
          |inducedEdgeDiscrepancy graph Sᶜ| := by
      linarith [abs_sub (totalEdgeDiscrepancy graph)
        (inducedEdgeDiscrepancy graph S)]

theorem inducedEdgeDiscrepancy_univ_eq_total
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    inducedEdgeDiscrepancy graph Finset.univ = totalEdgeDiscrepancy graph := by
  simp [inducedEdgeDiscrepancy, totalEdgeDiscrepancy,
    inducedEdgeCount_univ]

theorem inducedEdgeDiscrepancy_empty
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    inducedEdgeDiscrepancy graph ∅ = 0 := by
  simp [inducedEdgeDiscrepancy, inducedEdgeCount_empty]

theorem crossEdgeDiscrepancy_complement_symmetric
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    crossEdgeDiscrepancy graph Sᶜ = crossEdgeDiscrepancy graph S := by
  simp only [crossEdgeDiscrepancy, crossEdgeCount_complement_symmetric,
    compl_compl]
  ring

end PaperProgress

namespace PaperProgress

noncomputable def sequenceInducedDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact inducedEdgeDiscrepancy (graphs n) S

noncomputable def sequenceCrossDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact crossEdgeDiscrepancy (graphs n) S

noncomputable def sequenceTotalDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) : ℝ := by
  classical
  exact totalEdgeDiscrepancy (graphs n)

noncomputable def UniformInducedEdgeDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset (Fin n),
    |sequenceInducedDiscrepancy graphs n S| ≤ ε * (n : ℝ) ^ 2

noncomputable def UniformCutEdgeDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset (Fin n),
    |sequenceCrossDiscrepancy graphs n S| ≤ ε * (n : ℝ) ^ 2

theorem uniformInducedEdgeDiscrepancy_implies_uniformCut
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hinduced : UniformInducedEdgeDiscrepancy graphs) :
    UniformCutEdgeDiscrepancy graphs := by
  classical
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := hinduced (ε / 3) hthird
  refine ⟨N, ?_⟩
  intro n hn S
  have htotal : |sequenceTotalDiscrepancy graphs n| ≤
      (ε / 3) * (n : ℝ) ^ 2 := by
    have h := hN n hn Finset.univ
    simpa [sequenceTotalDiscrepancy, sequenceInducedDiscrepancy,
      inducedEdgeDiscrepancy_univ_eq_total] using h
  have hS := hN n hn S
  have hC := hN n hn Sᶜ
  have hcut := crossEdgeDiscrepancy_abs_le (graphs n) S
  change |sequenceCrossDiscrepancy graphs n S| ≤
    |sequenceTotalDiscrepancy graphs n| +
      |sequenceInducedDiscrepancy graphs n S| +
      |sequenceInducedDiscrepancy graphs n Sᶜ| at hcut
  calc
    |sequenceCrossDiscrepancy graphs n S| ≤
        |sequenceTotalDiscrepancy graphs n| +
          |sequenceInducedDiscrepancy graphs n S| +
          |sequenceInducedDiscrepancy graphs n Sᶜ| := hcut
    _ ≤ (ε / 3) * (n : ℝ) ^ 2 +
          (ε / 3) * (n : ℝ) ^ 2 +
          (ε / 3) * (n : ℝ) ^ 2 :=
            add_le_add (add_le_add htotal hS) hC
    _ = ε * (n : ℝ) ^ 2 := by ring

end PaperProgress

namespace PaperProgress

theorem asymptoticallyRegular_of_bounded_additive_deviation
    (degree transformed : (n : ℕ) → Fin n → ℝ)
    (constant : ℝ)
    (hpointwise : ∀ n v,
      |transformed n v - (n : ℝ) / 2| ≤
        |degree n v - (n : ℝ) / 2| + constant)
    (hregular : Source_009.hf_n0029 degree) :
    Source_009.hf_n0029 transformed := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := hregular (ε / 2) hhalf
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * constant / ε)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (Nat.le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (Nat.le_max_right _ _).trans hn
  have hnreal : (N₂ : ℝ) ≤ n := by exact_mod_cast hn₂
  have hconstant_bound : constant ≤ (ε / 2) * (n : ℝ) := by
    have hNreal : 2 * constant / ε < (N₂ : ℝ) := hN₂
    have hNbound : 2 * constant < (N₂ : ℝ) * ε :=
      (div_lt_iff₀ hε).mp hNreal
    have hmul := mul_le_mul_of_nonneg_left hnreal (le_of_lt hε)
    nlinarith
  have hsum :
      (∑ v : Fin n, |transformed n v - (n : ℝ) / 2|) ≤
      (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) +
        (n : ℝ) * constant := by
    calc
      _ ≤ ∑ v : Fin n,
          (|degree n v - (n : ℝ) / 2| + constant) := by
            apply Finset.sum_le_sum
            intro v hv
            exact hpointwise n v
      _ = (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) +
            (n : ℝ) * constant := by simp [Finset.sum_add_distrib]
  have hsmall := hN₁ n hn₁
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have herror : (n : ℝ) * constant ≤
      (ε / 2) * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hconstant_bound hnnonneg
    nlinarith
  linarith

theorem graphDegree_complement_add_original
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) (v : Fin n) :
    graphDegree (fun m => (graphs m)ᶜ) n v +
      graphDegree graphs n v + 1 = (n : ℝ) := by
  classical
  letI : DecidableRel ((graphs n)ᶜ).Adj := fun _ _ => Classical.propDecidable _
  letI : DecidableRel (graphs n).Adj := fun _ _ => Classical.propDecidable _
  have hn : 0 < n := by have := v.isLt; omega
  have hdeg : (graphs n).degree v ≤ n - 1 := by
    have hlt := (graphs n).degree_lt_card_verts v
    simpa using Nat.le_sub_one_of_lt hlt
  have hc := (graphs n).degree_compl v
  have hnat : ((graphs n)ᶜ).degree v + (graphs n).degree v + 1 = n := by
    simp only [Fintype.card_fin] at hc
    omega
  unfold graphDegree
  exact_mod_cast hnat

theorem graphDegree_complement_deviation_le
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (n : ℕ) (v : Fin n) :
    |graphDegree (fun m => (graphs m)ᶜ) n v - (n : ℝ) / 2| ≤
      |graphDegree graphs n v - (n : ℝ) / 2| + 1 := by
  have h := graphDegree_complement_add_original graphs n v
  have heq : graphDegree (fun m => (graphs m)ᶜ) n v - (n : ℝ) / 2 =
      -(graphDegree graphs n v - (n : ℝ) / 2) - 1 := by
    linarith
  rw [heq]
  calc
    |-(graphDegree graphs n v - (n : ℝ) / 2) - 1| =
        |-(graphDegree graphs n v - (n : ℝ) / 2) + (-1 : ℝ)| := by ring
    _ ≤ |-(graphDegree graphs n v - (n : ℝ) / 2)| + |(-1 : ℝ)| :=
      abs_add_le _ _
    _ = |graphDegree graphs n v - (n : ℝ) / 2| + 1 := by
      rw [abs_neg]
      norm_num

theorem asymptoticallyRegular_complement
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hregular : Source_009.hf_n0029 (graphDegree graphs)) :
    Source_009.hf_n0029 (graphDegree (fun n => (graphs n)ᶜ)) := by
  apply asymptoticallyRegular_of_bounded_additive_deviation
    (graphDegree graphs) (graphDegree (fun n => (graphs n)ᶜ)) 1
  · exact graphDegree_complement_deviation_le graphs
  · exact hregular

end PaperProgress

namespace PaperProgress

noncomputable def sequenceEdgeCount
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) : ℕ := by
  classical
  exact (graphs n).edgeFinset.card

theorem degreeSum_deviation_le_sum_absolute
    (degree : (n : ℕ) → Fin n → ℝ) (n : ℕ) :
    |(∑ v : Fin n, degree n v) - (n : ℝ) ^ 2 / 2| ≤
      ∑ v : Fin n, |degree n v - (n : ℝ) / 2| := by
  have hsum :
      (∑ v : Fin n, (degree n v - (n : ℝ) / 2)) =
        (∑ v : Fin n, degree n v) - (n : ℝ) ^ 2 / 2 := by
    simp [Finset.sum_sub_distrib]
    ring
  rw [← hsum]
  simpa using (Finset.abs_sum_le_sum_abs
    (fun v : Fin n => degree n v - (n : ℝ) / 2) Finset.univ)

theorem graphDegree_sum_eq_twice_edges
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) :
    (∑ v : Fin n, graphDegree graphs n v) =
      2 * (sequenceEdgeCount graphs n : ℝ) := by
  classical
  unfold graphDegree
  change (∑ v : Fin n, ((graphs n).degree v : ℝ)) =
    2 * (((graphs n).edgeFinset.card : ℝ))
  exact_mod_cast (graphs n).sum_degrees_eq_twice_card_edges

theorem edgeDensity_deviation_le_degreeL1
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) :
    |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| ≤
      (∑ v : Fin n,
        |graphDegree graphs n v - (n : ℝ) / 2|) / 2 := by
  have h := degreeSum_deviation_le_sum_absolute (graphDegree graphs) n
  rw [graphDegree_sum_eq_twice_edges] at h
  calc
    |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| =
        |2 * (sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 2| / 2 := by
          have hrewrite : 2 * (sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 2 =
              2 * ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4) := by ring
          rw [hrewrite, abs_mul]
          norm_num
    _ ≤ (∑ v : Fin n,
        |graphDegree graphs n v - (n : ℝ) / 2|) / 2 := by
          gcongr

theorem totalEdgeDiscrepancy_le_degreeL1
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) :
    |sequenceTotalDiscrepancy graphs n| ≤
      (∑ v : Fin n,
        |graphDegree graphs n v - (n : ℝ) / 2|) / 2 + (n : ℝ) / 4 := by
  classical
  have hchoose : ((n.choose 2 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    simpa using (Nat.cast_choose_two (K := ℝ) n)
  have hsplit : sequenceTotalDiscrepancy graphs n =
      ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4) +
        (n : ℝ) / 4 := by
    simp only [sequenceTotalDiscrepancy, totalEdgeDiscrepancy,
      sequenceEdgeCount, Fintype.card_fin]
    rw [hchoose]
    ring
  rw [hsplit]
  calc
    |((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4) +
        (n : ℝ) / 4| ≤
        |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| +
          |(n : ℝ) / 4| := abs_add_le _ _
    _ ≤ (∑ v : Fin n,
          |graphDegree graphs n v - (n : ℝ) / 2|) / 2 +
          (n : ℝ) / 4 := by
            have hn : 0 ≤ (n : ℝ) / 4 := by positivity
            rw [abs_of_nonneg hn]
            exact add_le_add (edgeDensity_deviation_le_degreeL1 graphs n) (le_refl _)

end PaperProgress

namespace PaperProgress

noncomputable def VanishingTotalEdgeDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |sequenceTotalDiscrepancy graphs n| ≤ ε * (n : ℝ) ^ 2

theorem asymptoticallyRegular_implies_vanishingTotalEdgeDiscrepancy
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hregular : Source_009.hf_n0029 (graphDegree graphs)) :
    VanishingTotalEdgeDiscrepancy graphs := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hregular ε hε
  have htwoε : (0 : ℝ) < 2 * ε := mul_pos (by norm_num) hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (Nat.le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (Nat.le_max_right _ _).trans hn
  have hNreal : (1 : ℝ) / (2 * ε) < (N₂ : ℝ) := hN₂
  have hNbound : (1 : ℝ) < (N₂ : ℝ) * (2 * ε) :=
    (div_lt_iff₀ htwoε).mp hNreal
  have hnreal : (N₂ : ℝ) ≤ n := by exact_mod_cast hn₂
  have hbound : (1 : ℝ) ≤ 2 * ε * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hnreal (le_of_lt htwoε)
    nlinarith
  have hnpos : 0 < (n : ℝ) := by
    have hnNat : 0 < n := by
      have hpositive : (0 : ℝ) < (N₂ : ℝ) := by
        have hdiv : (0 : ℝ) < 1 / (2 * ε) := div_pos (by norm_num) htwoε
        linarith
      have hn₂nat : 0 < N₂ := by exact_mod_cast hpositive
      omega
    exact_mod_cast hnNat
  have horder : (n : ℝ) / 4 ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hnpos)
    nlinarith
  have hl1 := hN₁ n hn₁
  have hedge := totalEdgeDiscrepancy_le_degreeL1 graphs n
  linarith

end PaperProgress

namespace PaperProgress

noncomputable def LargeInducedSubgraphUniformity
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (subsets : (n : ℕ) → Finset (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ S : Finset (Fin n), S ⊆ subsets n →
      |sequenceInducedDiscrepancy graphs n S| ≤
        ε * ((subsets n).card : ℝ) ^ 2

theorem uniformInducedEdgeDiscrepancy_restricts_to_large_subgraphs
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (subsets : (n : ℕ) → Finset (Fin n))
    (fraction : ℝ) (hfraction : 0 < fraction)
    (hlarge : ∃ N : ℕ, ∀ n ≥ N,
      fraction * (n : ℝ) ≤ ((subsets n).card : ℝ))
    (huniform : UniformInducedEdgeDiscrepancy graphs) :
    LargeInducedSubgraphUniformity graphs subsets := by
  obtain ⟨N₁, hN₁⟩ := hlarge
  intro ε hε
  have hscaled : 0 < ε * fraction ^ 2 := by positivity
  obtain ⟨N₂, hN₂⟩ := huniform (ε * fraction ^ 2) hscaled
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn S hS
  have hn₁ : N₁ ≤ n := (Nat.le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (Nat.le_max_right _ _).trans hn
  have hsize := hN₁ n hn₁
  have hnonneg : 0 ≤ fraction * (n : ℝ) :=
    mul_nonneg (le_of_lt hfraction) (Nat.cast_nonneg n)
  have hcard : 0 ≤ ((subsets n).card : ℝ) := Nat.cast_nonneg _
  have hsquare : (fraction * (n : ℝ)) ^ 2 ≤
      ((subsets n).card : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsize)
      (add_nonneg hnonneg hcard)]
  have hmul := mul_le_mul_of_nonneg_left hsquare (le_of_lt hε)
  calc
    |sequenceInducedDiscrepancy graphs n S| ≤
        (ε * fraction ^ 2) * (n : ℝ) ^ 2 := hN₂ n hn₂ S
    _ = ε * (fraction * (n : ℝ)) ^ 2 := by ring
    _ ≤ ε * ((subsets n).card : ℝ) ^ 2 := hmul

end PaperProgress

namespace PaperProgress

theorem adjacencyMatrix_column_sum_eq_degree
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (w : Vertex) :
    (∑ u : Vertex, PaperExtension.node_n0028_adjacencyMatrix graph u w) =
      (graph.degree w : ℝ) := by
  calc
    _ = ∑ u : Vertex,
          PaperExtension.node_n0028_adjacencyMatrix graph w u := by
            apply Finset.sum_congr rfl
            intro u hu
            exact PaperExtension.node_n0028_adjacencyMatrix_symmetric graph u w
    _ = (graph.degree w : ℝ) := adjacencyMatrix_row_sum_eq_degree graph w

theorem twoStepWalkCount_eq_sum_degree_squares
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (twoStepWalkCount graph : ℝ) =
      ∑ w : Vertex, (graph.degree w : ℝ) ^ 2 := by
  classical
  let A := PaperExtension.node_n0028_adjacencyMatrix graph
  have hA (u v : Vertex) :
      (commonNeighborCount graph u v : ℝ) =
        ∑ w : Vertex, A u w * A w v := by
    rw [← adjacencyMatrix_square_entry]
    rfl
  calc
    (twoStepWalkCount graph : ℝ) =
        ∑ u : Vertex, ∑ v : Vertex,
          ∑ w : Vertex, A u w * A w v := by
            simp [twoStepWalkCount, hA]
    _ = ∑ u : Vertex, ∑ w : Vertex,
          ∑ v : Vertex, A u w * A w v := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.sum_comm]
    _ = ∑ w : Vertex, ∑ u : Vertex,
          ∑ v : Vertex, A u w * A w v := by
            rw [Finset.sum_comm]
    _ = ∑ w : Vertex, (∑ u : Vertex, A u w) *
          (∑ v : Vertex, A w v) := by
            apply Finset.sum_congr rfl
            intro w hw
            rw [Fintype.sum_mul_sum]
    _ = ∑ w : Vertex, (graph.degree w : ℝ) ^ 2 := by
            apply Finset.sum_congr rfl
            intro w hw
            rw [adjacencyMatrix_column_sum_eq_degree,
              adjacencyMatrix_row_sum_eq_degree]
            ring

end PaperProgress

namespace PaperProgress

theorem degreeVariance_eq_twoStep_moment
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (∑ v : Vertex,
      ((graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2) ^ 2) =
      (twoStepWalkCount graph : ℝ) -
        (Fintype.card Vertex : ℝ) *
          (∑ v : Vertex, (graph.degree v : ℝ)) +
        (Fintype.card Vertex : ℝ) ^ 3 / 4 := by
  rw [twoStepWalkCount_eq_sum_degree_squares]
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  simp
  rw [← Finset.mul_sum]
  ring

theorem degreeL1_squared_le_degreeVariance
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (∑ v : Vertex,
      |(graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2|) ^ 2 ≤
      (Fintype.card Vertex : ℝ) *
        (∑ v : Vertex,
          ((graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : Vertex =>
      |(graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2|)
    (fun _ : Vertex => (1 : ℝ))
  simpa [sq_abs, mul_comm] using h

end PaperProgress

namespace PaperProgress

theorem degreeL1_squared_le_twoStepMoment
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (∑ v : Vertex,
      |(graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2|) ^ 2 ≤
      (Fintype.card Vertex : ℝ) *
        ((twoStepWalkCount graph : ℝ) -
          2 * (Fintype.card Vertex : ℝ) *
            (graph.edgeFinset.card : ℝ) +
          (Fintype.card Vertex : ℝ) ^ 3 / 4) := by
  have hsum : (∑ v : Vertex, (graph.degree v : ℝ)) =
      2 * (graph.edgeFinset.card : ℝ) := by
    exact_mod_cast graph.sum_degrees_eq_twice_card_edges
  calc
    (∑ v : Vertex,
      |(graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2|) ^ 2 ≤
        (Fintype.card Vertex : ℝ) *
          (∑ v : Vertex,
            ((graph.degree v : ℝ) - (Fintype.card Vertex : ℝ) / 2) ^ 2) :=
      degreeL1_squared_le_degreeVariance graph
    _ = (Fintype.card Vertex : ℝ) *
          ((twoStepWalkCount graph : ℝ) -
            2 * (Fintype.card Vertex : ℝ) *
              (graph.edgeFinset.card : ℝ) +
            (Fintype.card Vertex : ℝ) ^ 3 / 4) := by
      rw [degreeVariance_eq_twoStep_moment, hsum]
      ring

theorem degreeL1_le_of_secondMoment
    (degree : (n : ℕ) → Fin n → ℝ)
    (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hvariance :
      (∑ v : Fin n, (degree n v - (n : ℝ) / 2) ^ 2) ≤
        ε ^ 2 * (n : ℝ) ^ 3) :
    (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) ≤
      ε * (n : ℝ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : Fin n => |degree n v - (n : ℝ) / 2|)
    (fun _ : Fin n => (1 : ℝ))
  have hcs' :
      (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) ^ 2 ≤
        (n : ℝ) *
          (∑ v : Fin n, (degree n v - (n : ℝ) / 2) ^ 2) := by
    simpa [sq_abs, mul_comm] using hcs
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hvariance hn
  have hsquare :
      (∑ v : Fin n, |degree n v - (n : ℝ) / 2|) ^ 2 ≤
        (ε * (n : ℝ) ^ 2) ^ 2 := by
    nlinarith [hcs', hmul]
  exact (sq_le_sq₀ (Finset.sum_nonneg fun v hv => abs_nonneg _)
    (mul_nonneg hε (by positivity))).mp hsquare

end PaperProgress

namespace PaperProgress

noncomputable def VanishingDegreeVariance
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (∑ v : Fin n,
      (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) ≤
        ε * (n : ℝ) ^ 3

theorem asymptoticallyRegular_implies_vanishingDegreeVariance
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hregular : Source_009.hf_n0029 (graphDegree graphs)) :
    VanishingDegreeVariance graphs := by
  intro ε hε
  obtain ⟨N, hN⟩ := hregular ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hsum :
      (∑ v : Fin n,
        (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) ≤
        (n : ℝ) *
          (∑ v : Fin n,
            |graphDegree graphs n v - (n : ℝ) / 2|) := by
    calc
      _ ≤ ∑ v : Fin n,
          (n : ℝ) * |graphDegree graphs n v - (n : ℝ) / 2| := by
            apply Finset.sum_le_sum
            intro v hv
            have hbound := graphDegree_deviation_le_order graphs n v
            have habs := abs_nonneg (graphDegree graphs n v - (n : ℝ) / 2)
            have hmul := mul_le_mul_of_nonneg_right hbound habs
            nlinarith [sq_abs (graphDegree graphs n v - (n : ℝ) / 2)]
      _ = (n : ℝ) *
            (∑ v : Fin n,
              |graphDegree graphs n v - (n : ℝ) / 2|) := by
            rw [Finset.mul_sum]
  have hsmall := hN n hn
  have hnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hsmall hnonneg
  nlinarith [hsum, hmul]

theorem vanishingDegreeVariance_implies_asymptoticallyRegular
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hvariance : VanishingDegreeVariance graphs) :
    Source_009.hf_n0029 (graphDegree graphs) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hvariance (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  exact degreeL1_le_of_secondMoment (graphDegree graphs) n ε
    (le_of_lt hε) (hN n hn)

theorem asymptoticallyRegular_iff_vanishingDegreeVariance
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    Source_009.hf_n0029 (graphDegree graphs) ↔
      VanishingDegreeVariance graphs := by
  constructor
  · exact asymptoticallyRegular_implies_vanishingDegreeVariance graphs
  · exact vanishingDegreeVariance_implies_asymptoticallyRegular graphs

end PaperProgress

namespace PaperProgress

noncomputable def sequenceTwoStepWalkCount
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) : ℕ := by
  classical
  exact twoStepWalkCount (graphs n)

theorem sequenceDegreeVariance_eq_moments
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) :
    (∑ v : Fin n,
      (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) =
      (sequenceTwoStepWalkCount graphs n : ℝ) -
        2 * (n : ℝ) * (sequenceEdgeCount graphs n : ℝ) +
        (n : ℝ) ^ 3 / 4 := by
  classical
  have h := degreeVariance_eq_twoStep_moment (graphs n)
  have hsum : (∑ v : Fin n, ((graphs n).degree v : ℝ)) =
      2 * (sequenceEdgeCount graphs n : ℝ) :=
    graphDegree_sum_eq_twice_edges graphs n
  simp only [Fintype.card_fin] at h
  rw [hsum] at h
  change (∑ v : Fin n,
      (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) =
      (sequenceTwoStepWalkCount graphs n : ℝ) -
        2 * (n : ℝ) * (sequenceEdgeCount graphs n : ℝ) +
        (n : ℝ) ^ 3 / 4
  calc
    _ = (sequenceTwoStepWalkCount graphs n : ℝ) -
          (n : ℝ) * (2 * (sequenceEdgeCount graphs n : ℝ)) +
          (n : ℝ) ^ 3 / 4 := by
            simpa [graphDegree, sequenceTwoStepWalkCount] using h
    _ = (sequenceTwoStepWalkCount graphs n : ℝ) -
          2 * (n : ℝ) * (sequenceEdgeCount graphs n : ℝ) +
          (n : ℝ) ^ 3 / 4 := by ring

end PaperProgress

namespace PaperProgress

noncomputable def BalancedDegreePathMoments
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4| ≤
      ε * (n : ℝ) ^ 3 ∧
    |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| ≤
      ε * (n : ℝ) ^ 2

theorem balancedDegreePathMoments_implies_vanishingVariance
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hmoments : BalancedDegreePathMoments graphs) :
    VanishingDegreeVariance graphs := by
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := hmoments (ε / 3) hthird
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hpath, hedge⟩ := hN n hn
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmoment := sequenceDegreeVariance_eq_moments graphs n
  have hrepr :
      (sequenceTwoStepWalkCount graphs n : ℝ) -
        2 * (n : ℝ) * (sequenceEdgeCount graphs n : ℝ) +
        (n : ℝ) ^ 3 / 4 =
      ((sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4) -
        2 * (n : ℝ) *
          ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4) := by
    ring
  rw [hrepr] at hmoment
  have htriangle :
      (∑ v : Fin n,
        (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) ≤
      |(sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4| +
        2 * (n : ℝ) *
          |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| := by
    rw [hmoment]
    calc
      ((sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4) -
          2 * (n : ℝ) *
            ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4) ≤
        |((sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4) -
          2 * (n : ℝ) *
            ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4)| :=
          le_abs_self _
      _ ≤ |(sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4| +
          |2 * (n : ℝ) *
            ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4)| :=
              abs_sub _ _
      _ = |(sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4| +
          2 * (n : ℝ) *
            |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| := by
              rw [abs_mul, abs_of_nonneg (by positivity :
                0 ≤ (2 : ℝ) * (n : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hedge
    (by positivity : 0 ≤ (2 : ℝ) * (n : ℝ))
  nlinarith [htriangle, hpath, hmul]

theorem balancedDegreePathMoments_implies_almostRegular
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hmoments : BalancedDegreePathMoments graphs) :
    Source_009.hf_n0029 (graphDegree graphs) := by
  exact vanishingDegreeVariance_implies_asymptoticallyRegular graphs
    (balancedDegreePathMoments_implies_vanishingVariance graphs hmoments)

end PaperProgress

namespace PaperProgress

theorem almostRegular_implies_balancedDegreePathMoments
    (graphs : (n : ℕ) → SimpleGraph (Fin n))
    (hregular : Source_009.hf_n0029 (graphDegree graphs)) :
    BalancedDegreePathMoments graphs := by
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨N₁, hN₁⟩ := hregular (ε / 3) hthird
  obtain ⟨N₂, hN₂⟩ :=
    (asymptoticallyRegular_implies_vanishingDegreeVariance graphs hregular)
      (ε / 3) hthird
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (Nat.le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (Nat.le_max_right _ _).trans hn
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdegree := hN₁ n hn₁
  have hvariance := hN₂ n hn₂
  have hedge := edgeDensity_deviation_le_degreeL1 graphs n
  have hedge_bound :
      |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| ≤
        (ε / 6) * (n : ℝ) ^ 2 := by
    linarith
  have hmoment := sequenceDegreeVariance_eq_moments graphs n
  have hrepr :
      (sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4 =
        (∑ v : Fin n,
          (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) +
          2 * (n : ℝ) *
            ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4) := by
    nlinarith [hmoment]
  have hvariance_nonneg : 0 ≤
      (∑ v : Fin n,
        (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) := by
    apply Finset.sum_nonneg
    intro v hv
    positivity
  have hpath :
      |(sequenceTwoStepWalkCount graphs n : ℝ) - (n : ℝ) ^ 3 / 4| ≤
        ε * (n : ℝ) ^ 3 := by
    rw [hrepr]
    calc
      |(∑ v : Fin n,
          (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) +
          2 * (n : ℝ) *
            ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4)| ≤
        |(∑ v : Fin n,
          (graphDegree graphs n v - (n : ℝ) / 2) ^ 2)| +
          |2 * (n : ℝ) *
            ((sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4)| :=
              abs_add_le _ _
      _ = (∑ v : Fin n,
          (graphDegree graphs n v - (n : ℝ) / 2) ^ 2) +
          2 * (n : ℝ) *
            |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| := by
            rw [abs_of_nonneg hvariance_nonneg, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * (n : ℝ))]
      _ ≤ (ε / 3) * (n : ℝ) ^ 3 +
          2 * (n : ℝ) * ((ε / 6) * (n : ℝ) ^ 2) := by
            exact add_le_add hvariance
              (mul_le_mul_of_nonneg_left hedge_bound (by positivity))
      _ ≤ ε * (n : ℝ) ^ 3 := by
            nlinarith [pow_nonneg hnnonneg 3, le_of_lt hε]
  constructor
  · exact hpath
  · calc
      |(sequenceEdgeCount graphs n : ℝ) - (n : ℝ) ^ 2 / 4| ≤
        (ε / 6) * (n : ℝ) ^ 2 := hedge_bound
      _ ≤ ε * (n : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (n : ℝ), le_of_lt hε]

theorem balancedDegreePathMoments_iff_almostRegular
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    BalancedDegreePathMoments graphs ↔
      Source_009.hf_n0029 (graphDegree graphs) := by
  constructor
  · exact balancedDegreePathMoments_implies_almostRegular graphs
  · exact almostRegular_implies_balancedDegreePathMoments graphs

end PaperProgress

namespace PaperProgress

theorem inducedEdgeCount_eq_inducedGraph_edges
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    inducedEdgeCount graph S = (graph.induce (S : Set Vertex)).edgeFinset.card := by
  exact graph.card_filter_edgeFinset_toFinset_subset S

theorem inducedEdgeCount_le_choose_two
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    inducedEdgeCount graph S ≤ S.card.choose 2 := by
  classical
  rw [inducedEdgeCount_eq_inducedGraph_edges]
  have h := (graph.induce (S : Set Vertex)).card_edgeFinset_le_card_choose_two
  simpa using h

theorem inducedEdgeDiscrepancy_eq_inducedGraph_deviation
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (S : Finset Vertex) :
    inducedEdgeDiscrepancy graph S =
      ((graph.induce (S : Set Vertex)).edgeFinset.card : ℝ) -
        (S.card.choose 2 : ℝ) / 2 := by
  rw [inducedEdgeDiscrepancy, inducedEdgeCount_eq_inducedGraph_edges]

end PaperProgress

namespace PaperProgress

theorem commonNeighbor_square_le_degree_product
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (u v : Vertex) :
    (commonNeighborCount graph u v : ℝ) ^ 2 ≤
      (graph.degree u : ℝ) * (graph.degree v : ℝ) := by
  have hleft : (commonNeighborCount graph u v : ℝ) ≤
      (graph.degree u : ℝ) := by
    exact_mod_cast commonNeighborCount_le_degree_left graph u v
  have hright : (commonNeighborCount graph u v : ℝ) ≤
      (graph.degree v : ℝ) := by
    exact_mod_cast commonNeighborCount_le_degree_right graph u v
  calc
    (commonNeighborCount graph u v : ℝ) ^ 2 =
        (commonNeighborCount graph u v : ℝ) *
          (commonNeighborCount graph u v : ℝ) := by ring
    _ ≤ (graph.degree u : ℝ) *
          (commonNeighborCount graph u v : ℝ) :=
        mul_le_mul_of_nonneg_right hleft (Nat.cast_nonneg _)
    _ ≤ (graph.degree u : ℝ) * (graph.degree v : ℝ) :=
        mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg _)

theorem adjacencyMatrixFourthTrace_le_edgeCount_square
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    adjacencyMatrixFourthTrace graph ≤
      (2 * (graph.edgeFinset.card : ℝ)) ^ 2 := by
  rw [adjacencyMatrixFourthTrace_eq_commonNeighbor_squares]
  have hsum : (∑ u : Vertex, (graph.degree u : ℝ)) =
      2 * (graph.edgeFinset.card : ℝ) := by
    exact_mod_cast graph.sum_degrees_eq_twice_card_edges
  calc
    (∑ u : Vertex, ∑ v : Vertex,
        (commonNeighborCount graph u v : ℝ) ^ 2) ≤
      ∑ u : Vertex, ∑ v : Vertex,
        (graph.degree u : ℝ) * (graph.degree v : ℝ) := by
          apply Finset.sum_le_sum
          intro u hu
          apply Finset.sum_le_sum
          intro v hv
          exact commonNeighbor_square_le_degree_product graph u v
    _ = (∑ u : Vertex, (graph.degree u : ℝ)) *
          (∑ v : Vertex, (graph.degree v : ℝ)) := by
            rw [Fintype.sum_mul_sum]
    _ = (2 * (graph.edgeFinset.card : ℝ)) ^ 2 := by
          rw [hsum]
          ring

theorem orientedFourCycleCount_le_edgeCount_square
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (orientedFourCycleCount graph : ℝ) ≤
      (2 * (graph.edgeFinset.card : ℝ)) ^ 2 := by
  have hcycle : (orientedFourCycleCount graph : ℝ) ≤
      (closedFourWalkCount graph : ℝ) := by
    exact_mod_cast orientedFourCycleCount_le_closedWalkCount graph
  rw [← adjacencyMatrixFourthTrace_eq_closedFourWalkCount] at hcycle
  exact hcycle.trans (adjacencyMatrixFourthTrace_le_edgeCount_square graph)

theorem twoStepWalkCount_le_order_times_degreeSum
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (twoStepWalkCount graph : ℝ) ≤
      (Fintype.card Vertex : ℝ) *
        (∑ v : Vertex, (graph.degree v : ℝ)) := by
  rw [twoStepWalkCount_eq_sum_degree_squares]
  calc
    (∑ v : Vertex, (graph.degree v : ℝ) ^ 2) ≤
        ∑ v : Vertex,
          (Fintype.card Vertex : ℝ) * (graph.degree v : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            have hdegree : (graph.degree v : ℝ) ≤
                (Fintype.card Vertex : ℝ) := by
              exact_mod_cast le_of_lt (graph.degree_lt_card_verts v)
            calc
              (graph.degree v : ℝ) ^ 2 =
                  (graph.degree v : ℝ) * (graph.degree v : ℝ) := by ring
              _ ≤ (Fintype.card Vertex : ℝ) * (graph.degree v : ℝ) :=
                  mul_le_mul_of_nonneg_right hdegree (Nat.cast_nonneg _)
    _ = (Fintype.card Vertex : ℝ) *
          (∑ v : Vertex, (graph.degree v : ℝ)) := by
          rw [Finset.mul_sum]

theorem twoStepWalkCount_le_twice_order_times_edges
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (twoStepWalkCount graph : ℝ) ≤
      2 * (Fintype.card Vertex : ℝ) *
        (graph.edgeFinset.card : ℝ) := by
  have hsum : (∑ v : Vertex, (graph.degree v : ℝ)) =
      2 * (graph.edgeFinset.card : ℝ) := by
    exact_mod_cast graph.sum_degrees_eq_twice_card_edges
  calc
    (twoStepWalkCount graph : ℝ) ≤
      (Fintype.card Vertex : ℝ) *
        (∑ v : Vertex, (graph.degree v : ℝ)) :=
          twoStepWalkCount_le_order_times_degreeSum graph
    _ = 2 * (Fintype.card Vertex : ℝ) *
          (graph.edgeFinset.card : ℝ) := by rw [hsum]; ring

end PaperProgress

namespace PaperProgress

theorem edgeCount_square_le_order_times_twoStep
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (2 * (graph.edgeFinset.card : ℝ)) ^ 2 ≤
      (Fintype.card Vertex : ℝ) * (twoStepWalkCount graph : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : Vertex => (graph.degree v : ℝ))
    (fun _ : Vertex => (1 : ℝ))
  have hsum : (∑ v : Vertex, (graph.degree v : ℝ)) =
      2 * (graph.edgeFinset.card : ℝ) := by
    exact_mod_cast graph.sum_degrees_eq_twice_card_edges
  have hmoment := twoStepWalkCount_eq_sum_degree_squares graph
  simpa [hsum, ← hmoment, mul_comm] using hcs

theorem degreePathMoment_sandwich
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] :
    (2 * (graph.edgeFinset.card : ℝ)) ^ 2 ≤
      (Fintype.card Vertex : ℝ) * (twoStepWalkCount graph : ℝ) ∧
    (Fintype.card Vertex : ℝ) * (twoStepWalkCount graph : ℝ) ≤
      2 * (Fintype.card Vertex : ℝ) ^ 2 *
        (graph.edgeFinset.card : ℝ) := by
  constructor
  · exact edgeCount_square_le_order_times_twoStep graph
  · have h := twoStepWalkCount_le_twice_order_times_edges graph
    have hn : 0 ≤ (Fintype.card Vertex : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h hn
    nlinarith [hmul]

theorem asymptoticallyRegular_complement_iff
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    Source_009.hf_n0029 (graphDegree (fun n => (graphs n)ᶜ)) ↔
      Source_009.hf_n0029 (graphDegree graphs) := by
  constructor
  · intro h
    have h' := asymptoticallyRegular_complement
      (fun n => (graphs n)ᶜ) h
    simpa only [compl_compl] using h'
  · exact asymptoticallyRegular_complement graphs

end PaperProgress

namespace PaperProgress

theorem vanishingDegreeVariance_complement_iff
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    VanishingDegreeVariance (fun n => (graphs n)ᶜ) ↔
      VanishingDegreeVariance graphs := by
  calc
    VanishingDegreeVariance (fun n => (graphs n)ᶜ) ↔
        Source_009.hf_n0029 (graphDegree (fun n => (graphs n)ᶜ)) :=
      (asymptoticallyRegular_iff_vanishingDegreeVariance _).symm
    _ ↔ Source_009.hf_n0029 (graphDegree graphs) :=
      asymptoticallyRegular_complement_iff graphs
    _ ↔ VanishingDegreeVariance graphs :=
      asymptoticallyRegular_iff_vanishingDegreeVariance graphs

theorem fewExceptionalVertices_complement_iff
    (graphs : (n : ℕ) → SimpleGraph (Fin n)) :
    VanishingExceptionalVertexFraction (graphDegree (fun n => (graphs n)ᶜ)) ↔
      VanishingExceptionalVertexFraction (graphDegree graphs) := by
  calc
    VanishingExceptionalVertexFraction (graphDegree (fun n => (graphs n)ᶜ)) ↔
        Source_009.hf_n0029 (graphDegree (fun n => (graphs n)ᶜ)) :=
      (graphFamily_almostRegular_iff_few_exceptional_vertices _).symm
    _ ↔ Source_009.hf_n0029 (graphDegree graphs) :=
      asymptoticallyRegular_complement_iff graphs
    _ ↔ VanishingExceptionalVertexFraction (graphDegree graphs) :=
      graphFamily_almostRegular_iff_few_exceptional_vertices graphs

end PaperProgress
