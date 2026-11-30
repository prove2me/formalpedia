-- Prove2me | Theorems.hex_ef.hex_19.Thm_GlobalTheory_thetaPt_eq_unit_mul_th
-- name    : GlobalTheory.thetaPt_eq_unit_mul_th
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:38:48.939592+00:00
-- url     : https://prove2.me/theorems/ef197d8f-ad51-59c0-bc26-9346ae8c0b5b
-- title:
--   Global Theory: theta Pt eq unit mul th
-- statement:
--   The Global Theory construction uses the theta Pt eq unit mul th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPtEqUnitMulTh.lean#L329-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPtEqUnitMulTh.lean#L329-L356

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open Classical ThetaCompare

theorem GlobalTheory.thetaPt_eq_unit_mul_th : Laws → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (I : Type) (x : I → (baseOver (Sp S.R) ⟶ ρ.P.A)) (a : I → S.Gam) (v : I → S.R), (∀ i, x i ^ (S.r * S.N) = ρ.pt (a i)) → IsThetaPtOver ρ.P (S.r * S.N) x (fun i => fn (v i)) → ∃ c : (S.R)ˣ, ∀ i, ∃ e : ℕ, (v i : Ω) = (c : S.R) * algebraMap o Ω (S.ζ ^ e) * S.th (a i) := by sorry
