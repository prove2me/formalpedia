-- Prove2me | Theorems.hex_f4.hex_3d.Thm_GroundTheory_Global_map_cycSubOne
-- name    : GroundTheory.Global.map_cycSubOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:00:56.387508+00:00
-- url     : https://prove2.me/theorems/f43d9084-0ffd-55fd-86a6-ddbadabc5506
-- title:
--   Global: map cyc Sub One
-- statement:
--   The Global construction uses the map cyc Sub One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequality/HerbrandClass.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequality/HerbrandClass.lean#L22-L25

import Mathlib
import Definitions.hex_98.hex_d6.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand
import Definitions.hex_8a.hex_43.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnits
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh Module
open scoped NumberField.LiesOver
open SemiLocal (PlacesOver)
noncomputable section
variable {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]

theorem GroundTheory.Global.map_cycSubOne {ρA : Representation ℤ G A} {ρB : Representation ℤ G B} {f : A →+ B}
    (hf : ∀ g a, f (ρA g a) = ρB g (f a)) (σ : G) (a : A) :
    f (cycSubOne ρA σ a) = cycSubOne ρB σ (f a) := by sorry
