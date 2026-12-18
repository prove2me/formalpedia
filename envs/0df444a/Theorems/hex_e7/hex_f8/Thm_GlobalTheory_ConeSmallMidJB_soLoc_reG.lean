-- Prove2me | Theorems.hex_e7.hex_f8.Thm_GlobalTheory_ConeSmallMidJB_soLoc_reG
-- name    : GlobalTheory.ConeSmallMidJB.soLoc_reG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:41:13.352416+00:00
-- url     : https://prove2.me/theorems/e7f8810f-e85d-5e3e-85e7-a3a7b5b2bc5a
-- title:
--   Cone Small Mid JB: so Loc re G
-- statement:
--   The Cone Small Mid JB construction uses the so Loc re G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedTripleIsotropicPlane.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedTripleIsotropicPlane.lean#L24-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTriplePlaneIntegralStatement
import Definitions.hex_5d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedTripleIsotropicPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSmallMidJB.soLoc_reG {B : Base F E} {a b : ℕ} {G₁ : Geo σ a b} {V : Spc F E a} {V' : Spc F E b} {W₁' : Spc F E (a + b)}
    {v₁ : Pl F} (t : E →ₐ[F] Fv F v₁) :
    (reG G₁ V V' W₁').M'.SoLoc B.ψ t = G₁.M'.SoLoc B.ψ t := by sorry
