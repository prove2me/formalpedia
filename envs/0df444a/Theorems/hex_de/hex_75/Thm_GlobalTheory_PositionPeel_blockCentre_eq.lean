-- Prove2me | Theorems.hex_de.hex_75.Thm_GlobalTheory_PositionPeel_blockCentre_eq
-- name    : GlobalTheory.PositionPeel.blockCentre_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:13:32.117837+00:00
-- url     : https://prove2.me/theorems/de755c53-b7ff-525c-9043-38f409c9b6de
-- title:
--   Position Peel: block Centre eq
-- statement:
--   The Position Peel construction uses the block Centre eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishes.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishes.lean#L61-L83

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Definitions.hex_ad.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSectionStatement
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUniqueStatement
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMulStatement
import Definitions.hex_3d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolicStatement
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
import Definitions.hex_cc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElementStatement
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicFrameTorusElementMatrixEqStatement
import Definitions.hex_b2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PositionPeel
open Matrix GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.PositionPeel.blockCentre_eq (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {i : Fin r}
    {e : (AF F ⊗[F] E)ˣ} {g a : GAd σ J} (hg : GlobalTheory.LeviBlockRealization.IsBlockCentre σ J X Y i e g)
    (ha : IsIdTorusElt σ J X Y (Pi.mulSingle i e) a) : g = a := by sorry
