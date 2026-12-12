-- Prove2me | Theorems.hex_e0.hex_06.Thm_HKOT23_FiniteSampler_rational_step_moment_gap
-- name    : HKOT23.FiniteSampler.rational_step_moment_gap
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:25:12.307629+00:00
-- url     : https://prove2.me/theorems/e006f2a4-53ea-5bf5-bf73-2484c15c7ae7
-- title:
--   Rational step moment gap
-- statement:
--   Rational step moment gap.
-- source:
--   Section 5 tomography compilation

import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal

open Classical in
theorem HKOT23.FiniteSampler.rational_step_moment_gap :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ, ∀ b : ℕ, 1 ≤ b → ∀ p : ℕ,
      let d : ℕ := 2^b
      ∃ (h₀ : ℕ) (g : Qubits h₀ → Matrix.unitaryGroup (Qubits b) ℂ)
        (num : Qubits h₀ → Section5IntegerMatrix d)
        (v : Qubits h₀ → Matrix.unitaryGroup (Fin d) ℂ)
        (H : IncoherentPurity.Adaptive.HaarBasis d) (δ : ℝ),
        (2:ℝ)^h₀ ≤ C*(b+1)^k ∧
        0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ C*(b+1)^k*(p+1)^k ∧
        (∀ w, (num w).Bounded 5) ∧
        (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
          q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) ∧
        (∀ w, (v w).val = Matrix.reindex (bitsEquivFin b) (bitsEquivFin b) (g w).val ∧
          (v w).val = (5:ℂ)⁻¹ • (num w).toRational.toComplex) ∧
        ∀ s : ℕ, s ≤ p →
          let A := (Fintype.card (Qubits h₀):ℝ)⁻¹ • ∑ w, unitaryMomentMap d s (v w)
          let P := averagedMoment d s (haarReferenceLaw H)
          A*P=P ∧ P*A=P ∧ P*P=P ∧ ‖1-P‖ ≤ 1 ∧ ‖A-P‖ ≤ 1-δ := by sorry
