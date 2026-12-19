-- Prove2me | Theorems.hex_e4.hex_8d.Thm_GlobalTheory_TorRef_fineData_of_inCone
-- name    : GlobalTheory.TorRef.fineData_of_inCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:36:21.580488+00:00
-- url     : https://prove2.me/theorems/e48d6fa4-bebc-5858-bd3d-531a393ec215
-- title:
--   Tor Ref: fine Data of in Cone
-- statement:
--   The Tor Ref construction uses the fine Data of in Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FineDataOfCone.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FineDataOfCone.lean#L18-L53

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvrStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfValuationLeAllDvrStatement
import Definitions.hex_43.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.fineData_of_inCone : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (m N : ℕ)
    (γ : Fin m → LinearMap.BilinForm ℤ P.D.toPre.X), IsCN R → P.TorsionIso → InCone P.D.toPre γ → IsFine N γ →
    FineData P.D.toPre N := by sorry
