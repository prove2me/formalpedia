-- Prove2me | Theorems.hex_f6.hex_0b.Thm_GlobalTheory_StabBounded_cA_piInf
-- name    : GlobalTheory.StabBounded.cA_piInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:11:18.70711+00:00
-- url     : https://prove2.me/theorems/f60bc249-c670-509d-8f47-a7b8574a10e5
-- title:
--   Stab Bounded: c A pi Inf
-- statement:
--   The Stab Bounded construction uses the c A pi Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativelyCompactStabilizer.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativelyCompactStabilizer.lean#L16-L25

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_7a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBoundedStatement
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupBoundedEntriesCompactStatement
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimageStatement
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChangeStatement
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.WeilM GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.StabBounded

theorem GlobalTheory.StabBounded.cA_piInf {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) (z : AE F E) :
    piInf τ (cA σ z) = star (piInf τ z) := by sorry
