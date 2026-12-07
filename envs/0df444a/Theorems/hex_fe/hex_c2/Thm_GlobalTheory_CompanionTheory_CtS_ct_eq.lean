-- Prove2me | Theorems.hex_fe.hex_c2.Thm_GlobalTheory_CompanionTheory_CtS_ct_eq
-- name    : GlobalTheory.CompanionTheory.CtS.ct_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:31:58.952112+00:00
-- url     : https://prove2.me/theorems/fec2bffb-4726-5cee-bde7-4ba7c9bbf526
-- title:
--   Ct S: ct eq
-- statement:
--   The Ct S construction uses the ct eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintZero.lean#L81-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintZero.lean#L81-L146

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_37.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIndicatorFormulaStatement
import Definitions.hex_54.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOrderBoundedHeckeSupportStatement
import Definitions.hex_a5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIntegralIffStatement
import Definitions.hex_65.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockInverseIntegralIffStatement
import Definitions.hex_1d.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetOrderAddStatement
import Definitions.hex_e6.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermHeckeFormulaStatement
import Definitions.hex_96.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIndicatorIntegralIndexStatement
import Definitions.hex_71.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIndexEqDiagonalStatement
import Definitions.hex_69.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalLatticeIndexPowStatement
import Definitions.hex_20.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterBlockValueStatement
import Definitions.hex_a4.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfBlockValueStatement
import Definitions.hex_2f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeVectorLinearCombinationStatement
import Definitions.hex_d0.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakeEigenvaluePairDecompositionStatement
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_aa.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS
set_option maxHeartbeats 1600000

theorem GlobalTheory.CompanionTheory.CtS.ct_eq (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (h : a + b = n) (w : Pl E) (c : ℂˣ)
    (ϖ : w.adicCompletion E) (hw : IsSplitAt w) (hϖ : IsUnifV E w ϖ) (k : ℕ) (hk : k ≤ n) (m : GLw a w × GLw b w) :
    ctT h w (GlobalTheory.SmGL.unrChar (w.adicCompletion E) c) ϖ k m =
      ∑ p ∈ pairs a b k, coef (qV E w) c a b p.1 p.2 * (Tj ℂ a (Ov E w) ϖ p.1 m.1 * Tj ℂ b (Ov E w) ϖ p.2 m.2) := by sorry
