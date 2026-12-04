-- Prove2me | Theorems.hex_e7.hex_a8.Thm_GlobalTheory_FlagPull_isQuasicoherent_and_hasFlag_pullback
-- name    : GlobalTheory.FlagPull.isQuasicoherent_and_hasFlag_pullback
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:57:55.409669+00:00
-- url     : https://prove2.me/theorems/e7a802da-7d23-5db1-82e4-c4324fcb21db
-- title:
--   Flag Pull: is Quasicoherent and has Flag pullback
-- statement:
--   The Flag Pull construction uses the is Quasicoherent and has Flag pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesLineBundleFlag.lean#L124-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesLineBundleFlag.lean#L124-L141

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.FlagPull

theorem GlobalTheory.FlagPull.isQuasicoherent_and_hasFlag_pullback {X Y : Scheme.{0}} (f : Y ⟶ X) {E : X.Modules}
    {l : List (LB X)} (h : HasFlag E l) :
    E.IsQuasicoherent ∧ HasFlag ((Scheme.Modules.pullback f).obj E) (l.map fun L => L.pull f) := by sorry
