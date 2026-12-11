import Mathlib

namespace CriticalDegreeSequence

def lowGraphAdj {Vertex : Type*}
    (graph : SimpleGraph Vertex) (degree : Vertex → ℕ)
    (minimumDegree : ℕ) (u v : Vertex) : Prop :=
  graph.Adj u v ∧ degree u = minimumDegree ∧ degree v = minimumDegree

theorem lowGraphAdj_symm {Vertex : Type*}
    (graph : SimpleGraph Vertex) (degree : Vertex → ℕ)
    (minimumDegree : ℕ) {u v : Vertex}
    (h : lowGraphAdj graph degree minimumDegree u v) :
    lowGraphAdj graph degree minimumDegree v u := by
  rcases h with ⟨huv, hu, hv⟩
  exact ⟨huv.symm, hv, hu⟩

end CriticalDegreeSequence

namespace PaperExtension

def node_n0030_smoothDegreeSequence
    (degreeCount : ℕ → ℕ → ℕ) (limitFrequency : ℕ → ℝ) : Prop :=
  ∀ degree, Filter.Tendsto
    (fun size : ℕ => (degreeCount size degree : ℝ) / size)
    Filter.atTop (nhds (limitFrequency degree))

end PaperExtension

namespace CriticalDegreeSequence

theorem smoothDegreeSequence_limit_unique
    (degreeCount : ℕ → ℕ → ℕ)
    (first second : ℕ → ℝ)
    (hfirst : PaperExtension.node_n0030_smoothDegreeSequence degreeCount first)
    (hsecond : PaperExtension.node_n0030_smoothDegreeSequence degreeCount second) :
    first = second := by
  funext degree
  exact tendsto_nhds_unique (hfirst degree) (hsecond degree)

end CriticalDegreeSequence

namespace CriticalDegreeSequence

noncomputable def lowGraph
    {Vertex : Type*} [Fintype Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (minimumDegree : ℕ) :
    SimpleGraph {vertex : Vertex // graph.degree vertex = minimumDegree} :=
  graph.induce {vertex | graph.degree vertex = minimumDegree}

theorem lowGraph_adj_iff
    {Vertex : Type*} [Fintype Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (minimumDegree : ℕ)
    (u v : {vertex : Vertex // graph.degree vertex = minimumDegree}) :
    (lowGraph graph minimumDegree).Adj u v ↔
      lowGraphAdj graph (fun x => graph.degree x) minimumDegree u v := by
  simp [lowGraph, lowGraphAdj, u.property, v.property]

end CriticalDegreeSequence

namespace CriticalDegreeSequence

theorem lowGraph_neighbor_count_le_minimumDegree
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (minimumDegree : ℕ)
    (vertex : {v : Vertex // graph.degree v = minimumDegree}) :
    ((graph.neighborFinset vertex.1).filter
      (fun neighbor => graph.degree neighbor = minimumDegree)).card ≤
        minimumDegree := by
  calc
    ((graph.neighborFinset vertex.1).filter
        (fun neighbor => graph.degree neighbor = minimumDegree)).card ≤
      (graph.neighborFinset vertex.1).card :=
        Finset.card_filter_le _ _
    _ = graph.degree vertex.1 := by simp
    _ = minimumDegree := vertex.property

end CriticalDegreeSequence

namespace CriticalDegreeSequence

theorem lowGraph_has_same_degree_neighbor_of_positive_count
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (minimumDegree : ℕ) (vertex : Vertex)
    (hpositive : 0 < ((graph.neighborFinset vertex).filter
      (fun neighbor => graph.degree neighbor = minimumDegree)).card) :
    ∃ neighbor, graph.Adj vertex neighbor ∧
      graph.degree neighbor = minimumDegree := by
  obtain ⟨neighbor, hmem⟩ := Finset.card_pos.mp hpositive
  simp only [Finset.mem_filter] at hmem
  exact ⟨neighbor, (by simpa using hmem.1), hmem.2⟩

end CriticalDegreeSequence


namespace CriticalDegreeSequence

theorem lowGraph_positive_neighbor_count_iff
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (minimumDegree : ℕ)
    (vertex : {v : Vertex // graph.degree v = minimumDegree}) :
    0 < ((graph.neighborFinset vertex.1).filter
      (fun neighbor => graph.degree neighbor = minimumDegree)).card ↔
    ∃ neighbor : {v : Vertex // graph.degree v = minimumDegree},
      (lowGraph graph minimumDegree).Adj vertex neighbor := by
  constructor
  · intro hpositive
    obtain ⟨neighbor, hadj, hdegree⟩ :=
      lowGraph_has_same_degree_neighbor_of_positive_count
        graph minimumDegree vertex.1 hpositive
    refine ⟨⟨neighbor, hdegree⟩, ?_⟩
    exact (lowGraph_adj_iff graph minimumDegree vertex ⟨neighbor, hdegree⟩).2
      ⟨hadj, vertex.property, hdegree⟩
  · rintro ⟨neighbor, hadj⟩
    have hadj' :=
      (lowGraph_adj_iff graph minimumDegree vertex neighbor).1 hadj
    apply Finset.card_pos.mpr
    refine ⟨neighbor.1, ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨by simpa using hadj'.1, neighbor.property⟩

end CriticalDegreeSequence
