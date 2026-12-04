-- Prove2me | Theorems.hex_ec.hex_05.Thm_GlobalTheory_BotPairSmall_CvEig_lam_int_mul
-- name    : GlobalTheory.BotPairSmall.CvEig.lam_int_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:27:16.85159+00:00
-- url     : https://prove2.me/theorems/ec05ae5b-0c74-5f04-a4fb-361ffe0f965c
-- title:
--   Cv Eig: lam int mul
-- statement:
--   The Cv Eig construction uses the lam int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilSkewIdealLatticeUnitVectorUnimodularEigen.lean#L51-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilSkewIdealLatticeUnitVectorUnimodularEigen.lean#L51-L105

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_af.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilSkewIdealLatticeUnitVectorUnimodularEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.CvEig
variable {D : D7}

theorem GlobalTheory.BotPairSmall.CvEig.lam_int_mul {N : ℕ} (𝔫 : Ideal (𝓞 D.host.E)) {h : GL (Fin N) (AE D)}
    (hL : Moves D h (skewLat D 𝔫 N)) {k : Matrix (Fin N) (Fin N) (AE D)} (hk : ∀ i j, k i j ∈ OhE D)
    (u : Fin N → AE D)
    (hu : ∀ i, (((h⁻¹ : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D))).mulVec u i ∈ OhE D) :
    ∀ i, (((h⁻¹ : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D))).mulVec (k.mulVec u) i ∈ OhE D := by sorry
