-- Prove2me | Theorems.hex_e3.hex_87.Thm_GlobalTheory_Izumi_exists_point_of_isLocalHom
-- name    : GlobalTheory.Izumi.exists_point_of_isLocalHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:02.972054+00:00
-- url     : https://prove2.me/theorems/e387284f-9d0b-5e8f-9fe7-9c383474876b
-- title:
--   Izumi: exists point of is Local Hom
-- statement:
--   The Izumi construction uses the exists point of is Local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroClassicalPointOfLocalHomAvoiding.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroClassicalPointOfLocalHomAvoiding.lean#L9-L32

import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_36.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoiding
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Izumi

theorem GlobalTheory.Izumi.exists_point_of_isLocalHom {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (x : M.Z)
    {p : ℕ} [Fact p.Prime] (χ : M.O x →+* OO p) [IsLocalHom χ] :
    ∃ y : Sp (OO p) ⟶ M.Z, y (cPt p) = x ∧ ∀ a : M.O x,
      M.val (gPt p ≫ y) a = ((χ a : OO p) : PadicAlgCl p) := by sorry
