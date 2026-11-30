-- Prove2me | Theorems.hex_fe.hex_3e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR_mem_of_map__V_6a02f97ad8fd
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevR_mem_of_map__V_6a02f97ad8fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:13.675128+00:00
-- url     : https://prove2.me/theorems/fe3e13f9-d80a-5ad6-a8b3-dea0dba9a8cc
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev R mem of map  V 6a02f97ad8fd: P2 M Formalism Main Notions Unused Slot80 Lev R mem of map  V 6a02f97ad8fd
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev R mem of map  V 6a02f97ad8fd construction uses the P2 M Formalism Main Notions Unused Slot80 Lev R mem of map  V 6a02f97ad8fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L126-L129

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevR_mem_of_map__V_6a02f97ad8fd {S : Submodule LL (V ⊗[Qp] B)} {z : V ⊗[Qp] B}
    (h : ιV PD (LL := LL) (V := V) z ∈ S.map (ιV PD (LL := LL) (V := V))) : z ∈ S := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevR».«mem_of_map_ιV» := P2M_Formalism_MainNotions_UnusedSlot80_LevR_mem_of_map__V_6a02f97ad8fd
