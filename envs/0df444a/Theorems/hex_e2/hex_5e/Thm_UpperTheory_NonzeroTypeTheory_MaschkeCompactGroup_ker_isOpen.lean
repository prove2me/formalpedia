-- Prove2me | Theorems.hex_e2.hex_5e.Thm_UpperTheory_NonzeroTypeTheory_MaschkeCompactGroup_ker_isOpen
-- name    : UpperTheory.NonzeroTypeTheory.MaschkeCompactGroup.ker_isOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:07.984941+00:00
-- url     : https://prove2.me/theorems/e25e54db-c73e-548f-9882-9a515aecb8b1
-- title:
--   Maschke Compact Group: ker is Open
-- statement:
--   The Maschke Compact Group construction uses the ker is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MaschkeCompactGroup.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/MaschkeCompactGroup.lean#L9-L15

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_6e.hex_03.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_MaschkeCompactGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory UpperTheory.NonzeroTypeTheory.MaschkeCompactGroup
variable {K : Type} [Group K] {m : ℕ}

theorem UpperTheory.NonzeroTypeTheory.MaschkeCompactGroup.ker_isOpen [TopologicalSpace K] [IsTopologicalGroup K] (V : Representation ℂ K (Fin m → ℂ))
    (hs : GlobalTheory.PRep.IsSmooth V) : IsOpen ((MonoidHom.ker V : Subgroup K) : Set K) := by sorry
