-- Prove2me | Theorems.hex_f6.hex_b6.Thm_GlobalTheory_CompanionTheory_CellFew_small_line
-- name    : GlobalTheory.CompanionTheory.CellFew.small_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:00:43.584574+00:00
-- url     : https://prove2.me/theorems/f6b602c2-17de-5e37-8b54-dd617eb9bcf7
-- title:
--   Cell Few: small line
-- statement:
--   The Cell Few construction uses the small line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L195-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L195-L219

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.CellFew.small_line (nb : hermA D p → G D p) (w : G D p) (e : AE D) (he2 : e * e = e) (hce : cA D e = e)
    (hcont0 : Continuous (fun y : hermS D p e => nb y.1)) (hnb0 : nb (0 : hermS D p e).1 = 1)
    (hsm : ∀ V ∈ 𝓝 (0 : AE D), ∀ M : ℕ, ∃ t : Fin M → ℚ, Function.Injective t ∧ ∀ j, incA D (t j : D.host.E) * e ∈ V)
    (Y : Mx D p p) (hY : adj Y = Y) (V : Set (G D p)) (hV : V ∈ 𝓝 (1 : G D p)) (M : ℕ) :
    ∃ t : Fin M → ℚ, Function.Injective t ∧
      ∀ j, w * nb (lineS e he2 hce Y hY (incA D (t j : D.host.E)) (cA_incA_rat _)).1 * w⁻¹ ∈ V := by sorry
