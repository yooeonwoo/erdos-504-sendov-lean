/-
Copyright 2026 The Formal Conjectures Authors.
The minimaxAngle definition originates in
google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/504.lean.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.Complex.Angle

@[expose] public section

open Real EuclideanGeometry

namespace Erdos504

noncomputable def minimaxAngle (N : ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc 0 π ∧
    ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        α ≤ EuclideanGeometry.angle x z y}

end Erdos504
