-- Prove2me | Theorems.hex_eb.hex_6f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_colSpan_one_e2580a6aa73e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_mem_colSpan_one_e2580a6aa73e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:43.731926+00:00
-- url     : https://prove2.me/theorems/eb6f69b7-ce97-5f60-b8a8-281677d24d89
-- title:
--   P2 M Formalism Basic Notions Examples  NZ mem col Span one e2580a6aa73e: P2 M Formalism Basic Notions Examples  NZ mem col Span one e2580a6aa73e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ mem col Span one e2580a6aa73e construction uses the P2 M Formalism Basic Notions Examples  NZ mem col Span one e2580a6aa73e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L21-L23

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_mem_colSpan_one_e2580a6aa73e {R K : Type} [CommRing R] [Field K] [Algebra R K] {k : ℕ} (x : Fin k → K) :
    x ∈ colSpan R (1 : Matrix (Fin k) (Fin k) K) ↔ ∀ a, x a ∈ (algebraMap R K).range := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«mem_colSpan_one» := P2M_Formalism_BasicNotions_Examples__NZ_mem_colSpan_one_e2580a6aa73e
