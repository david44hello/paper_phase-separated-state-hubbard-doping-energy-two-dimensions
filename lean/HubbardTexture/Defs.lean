-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Definitions that only the library `HubbardTexture` uses -/

@[expose] public section

noncomputable section

namespace HubbardTexture

/-! ## Pairs of momenta (Section 5) -/

section PairPart

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

section General

variable {M : Type*} [AddCommGroup M] {F : Type*} [NormedAddCommGroup F]

/-- The negative part `e_-(p) = (w(p) - μ)_-`. -/
def negE (w : M → ℝ) (μ : ℝ) (p : M) : ℝ := max 0 (μ - w p)

/-- `𝒰 = |e| + |e'| - ‖Φ(p) - Φ(p')‖²` of equation (5.3), where `e = w(p) - μ` and `e' = w(p') - μ`. -/
def pairU (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ := |w p - μ| + |w p' - μ| - ‖Φ p - Φ p'‖ ^ 2

/-- `𝒱 = e + e' - θ w(p - p')` of equation (5.3). -/
def pairE (θ : ℝ) (w : M → ℝ) (μ : ℝ) (p p' : M) : ℝ := (w p - μ) + (w p' - μ) - θ * w (p - p')

/-- `β = e_- + e'_- - (𝒰 - 𝒱)² / (4 𝒰)` of equation (5.4) as a real number, for `𝒰 ≠ 0`. (For `𝒰 = 0` Lean's division by
zero drops the last term.) -/
def pairBeta (θ : ℝ) (w : M → ℝ) (μ : ℝ) (Φ : M → F) (p p' : M) : ℝ :=
  negE w μ p + negE w μ p' - (pairU w μ Φ p p' - pairE θ w μ p p') ^ 2 / (4 * pairU w μ Φ p p')

end General

section Kernels

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M]

/-- The form of equation (5.2): `𝒬_θ(Γ) = ½ ∬ [w(p) + w(p') - θ w(p - p')] x(p, p') dp dp'`, for an integrable
integrand. In Theorem 5.3 it is integrable. -/
def pairQ {m n : ℕ} (ν : Measure M) (θ : ℝ) (w : M → ℝ) (Ph : M → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin n → M → Fin m → ℂ) : ℝ :=
  1 / 2 * ∫ z : M × M, (w z.1 + w z.2 - θ * w (z.1 - z.2)) * pairX Ph ψ z.1 z.2 ∂ν.prod ν

end Kernels

/-- The measure `dp / (2π)^d`. -/
def momMeasure (d : ℕ) : Measure (Mom d) := ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ • volume

end PairPart

end HubbardTexture
