-- Prove2me | Theorems.hex_ed.hex_48.Thm_GlobalTheory_CompanionTheory_DcosProduct_iw_chain
-- name    : GlobalTheory.CompanionTheory.DcosProduct.iw_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:15.847014+00:00
-- url     : https://prove2.me/theorems/ed48db73-ceb6-561e-adab-258af3ea74b4
-- title:
--   Dcos Product: iw chain
-- statement:
--   The Dcos Product construction uses the iw chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleCosetMultiplication.lean#L231-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleCosetMultiplication.lean#L231-L246

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DcosProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.DcosProduct.iw_chain {w : Pl E} {ϖ : (w.adicCompletion E)ˣ} (hϖ : IsUnifAt ϖ) {n : ℕ} {x x' : Fin n → ℤ}
    (hx : Antitone x) (hx' : Antitone x') :
    ∀ g ∈ iwGL n w, (tdiag ϖ x * tdiag ϖ x')⁻¹ * g * (tdiag ϖ x * tdiag ϖ x') ∈ iwGL n w →
      (tdiag ϖ x)⁻¹ * g * tdiag ϖ x ∈ iwGL n w := by sorry
