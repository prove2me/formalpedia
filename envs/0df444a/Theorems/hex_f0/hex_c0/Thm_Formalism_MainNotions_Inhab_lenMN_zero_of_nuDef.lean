-- Prove2me | Theorems.hex_f0.hex_c0.Thm_Formalism_MainNotions_Inhab_lenMN_zero_of_nuDef
-- name    : Formalism.MainNotions.Inhab.lenMN_zero_of_nuDef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:02.645207+00:00
-- url     : https://prove2.me/theorems/f0c00242-392b-56fc-8713-0460381e9829
-- title:
--   Inhab: len MN zero of nu Def
-- statement:
--   The Inhab construction uses the len MN zero of nu Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L44-L50

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.lenMN_zero_of_nuDef (D : D7) (L : SizeData₂ D) [∀ u, Subsingleton (D.div.Nu u).V] (h : DV.NuDef D L)
    (hr : ∀ w, D.what₂.places.ramIdx w ≠ 0) (u : D.what₂.Word) (w : D.what₂.places.Pl) : (L.lenMN u w : ℝ) = 0 := by sorry
