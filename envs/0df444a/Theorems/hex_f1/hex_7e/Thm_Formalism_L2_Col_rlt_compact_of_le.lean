-- Prove2me | Theorems.hex_f1.hex_7e.Thm_Formalism_L2_Col_rlt_compact_of_le
-- name    : Formalism.L2.Col.rlt_compact_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:53.851153+00:00
-- url     : https://prove2.me/theorems/f17e9b6d-e478-5402-9a2e-f653c6a7c876
-- title:
--   Col: rlt compact of le
-- statement:
--   The Col construction uses the rlt compact of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelTop.lean#L344-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelTop.lean#L344-L364

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] rlt_top rlt_topRing adeles_t2Space

theorem Formalism.L2.Col.rlt_compact_of_le (U : Subgroup (GL (Fin n) 𝒜)) (hU : K1 hc n ST SG ≤ U) (hUA : U ≤ UAd hc n)
    (hUS : U ≤ St (1 : GL (Fin n) 𝒜)) : IsCompact (U : Set (GL (Fin n) 𝒜)) := by sorry
