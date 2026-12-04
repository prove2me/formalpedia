-- Prove2me | Theorems.hex_ee.hex_95.Thm_GlobalTheory_GeoLevel_ModHalf_mem_of_finVec
-- name    : GlobalTheory.GeoLevel.ModHalf.mem_of_finVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:19:55.180983+00:00
-- url     : https://prove2.me/theorems/ee95fd2a-aced-5a95-9ecf-2eb7166a150d
-- title:
--   Mod Half: mem of fin Vec
-- statement:
--   The Mod Half construction uses the mem of fin Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedLatticeMapExists.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedLatticeMapExists.lean#L46-L52

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.ModHalf
set_option maxHeartbeats 1600000

theorem GlobalTheory.GeoLevel.ModHalf.mem_of_finVec {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (l : Level H) (V : HSp D)
    {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La] (ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (hι : LatEmb V ι) (x y : La) (w : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) (hw : w ∈ latGHat V 1)
    (h : finVec V (ι x) - finVec V (ι y) = l.M • w) : x - y ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) La) := by sorry
