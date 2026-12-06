-- Prove2me | Theorems.hex_ee.hex_06.Thm_GlobalTheory_SchrLocConst_eventually_forall_eq
-- name    : GlobalTheory.SchrLocConst.eventually_forall_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:08:33.547498+00:00
-- url     : https://prove2.me/theorems/ee06a3f9-3170-5bfa-8ac1-0bcf067ed6f4
-- title:
--   Schr Loc Const: eventually forall eq
-- statement:
--   The Schr Loc Const construction uses the eventually forall eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean#L25-L34

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
open GlobalTheory GlobalTheory.SchrLocConst
open Filter Topology

theorem GlobalTheory.SchrLocConst.eventually_forall_eq {U X Y : Type} [TopologicalSpace U] [TopologicalSpace X]
    (G : U × X → Y) (hG : IsLocallyConstant G) {K : Set X} (hK : IsCompact K) (u₀ : U) :
    ∀ᶠ u in 𝓝 u₀, ∀ x ∈ K, G (u, x) = G (u₀, x) := by sorry
