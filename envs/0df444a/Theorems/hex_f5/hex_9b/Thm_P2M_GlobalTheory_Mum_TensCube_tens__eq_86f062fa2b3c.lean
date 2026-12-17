-- Prove2me | Theorems.hex_f5.hex_9b.Thm_P2M_GlobalTheory_Mum_TensCube_tens__eq_86f062fa2b3c
-- name    : P2M_GlobalTheory_Mum_TensCube_tens__eq_86f062fa2b3c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:14:52.193759+00:00
-- url     : https://prove2.me/theorems/f59b8902-8181-55ae-8ed7-808e9bc7c2cf
-- title:
--   P2 M Global Theory Mum Tens Cube tens  eq 86f062fa2b3c: P2 M Global Theory Mum Tens Cube tens  eq 86f062fa2b3c
-- statement:
--   The P2 M Global Theory Mum Tens Cube tens  eq 86f062fa2b3c construction uses the P2 M Global Theory Mum Tens Cube tens  eq 86f062fa2b3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataCubicalStructureValues.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataCubicalStructureValues.lean#L23-L25

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven
import Definitions.hex_68.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataCubicalStructureValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensCube
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem P2M_GlobalTheory_Mum_TensCube_tens__eq_86f062fa2b3c (T : Tens D D' W) (k : (Fin r × Fin r) × Fin 4) : tensφ T.pr k = (tensHom T k).left := by sorry

alias «GlobalTheory».«Mum».«TensCube».«tensφ_eq» := P2M_GlobalTheory_Mum_TensCube_tens__eq_86f062fa2b3c
