-- Prove2me | Theorems.hex_fc.hex_17.Thm_PositivityTheory_BCUSide_HermitianLocalForms_Lem_norm_mem
-- name    : PositivityTheory.BCUSide.HermitianLocalForms.Lem.norm_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:44:07.358571+00:00
-- url     : https://prove2.me/theorems/fc1767dd-4da8-527e-af5e-1de53cc36728
-- title:
--   Lem: norm mem
-- statement:
--   The Lem construction uses the norm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/FiniteRefSign.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLemmas/FiniteRefSign.lean#L37-L37

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_49.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPolynomialInStatement
import Definitions.hex_2d.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassFirstStatement
import Definitions.hex_c8.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassSecondStatement
import Definitions.hex_e7.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassThirdStatement
import Definitions.hex_78.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolynomialChineseRemainderStatement
import Definitions.hex_5a.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvolutionCompatiblePolynomialStatement
import Definitions.hex_6d.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveHermitianPolynomialStatement
import Definitions.hex_fa.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMemNormGroupStatement
import Definitions.hex_f2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNonsplitSignPlacesStatement
import Definitions.hex_ae.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_FiniteRefSign
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
open PositivityTheory PositivityTheory.BCUSide PositivityTheory.BCUSide.HermitianLocalForms PositivityTheory.BCUSide.HermitianLocalForms.Lem

theorem PositivityTheory.BCUSide.HermitianLocalForms.Lem.norm_mem : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (k : Type) [Field k] [Algebra (maximalRealSubfield E) k] (r : ℕ) (Q : SelfRecip E r) (x : (k ⊗[(maximalRealSubfield E)] plus Q)ˣ), x ∈ norms Q k → Units.map (Algebra.norm k : k ⊗[(maximalRealSubfield E)] plus Q →* k) x ∈ GlobalTheory.QuadSymbol.normGroup (maximalRealSubfield E) E k := by sorry
