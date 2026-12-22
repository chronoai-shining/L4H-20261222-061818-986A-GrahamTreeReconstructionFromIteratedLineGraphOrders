import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.SetTheory.Cardinal.Finite

def gardenNextLine (X : Σ V : Type, SimpleGraph V) : Σ V : Type, SimpleGraph V :=
  ⟨X.2.edgeSet, X.2.lineGraph⟩

noncomputable def gardenOrder {V : Type} (T : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (gardenNextLine^[k] ⟨V, T⟩).1

def wishpool_target_prop : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (T : SimpleGraph V) (U : SimpleGraph W),
    T.IsTree → U.IsTree →
    (∀ k : ℕ, gardenOrder T k = gardenOrder U k) → Nonempty (T ≃g U)
