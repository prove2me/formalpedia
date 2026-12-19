-- Prove2me | Theorems.hex_f4.hex_04.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annNorm_list_prod__Ann_fee80aa6ab40
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_annNorm_list_prod__Ann_fee80aa6ab40
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:14.029177+00:00
-- url     : https://prove2.me/theorems/f404633d-f1c2-592c-b65f-125ea9500b2b
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ann Norm list prod  Ann fee80aa6ab40: P2 M Ground Theory PAdic Hodge Teich Lift ann Norm list prod  Ann fee80aa6ab40
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ann Norm list prod  Ann fee80aa6ab40 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ann Norm list prod  Ann fee80aa6ab40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L478-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L478-L484

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_annNorm_list_prod__Ann_fee80aa6ab40 (l : List T.Pt) (r : AnnRad ρ0 σ0) :
    T.annNorm ρ0 σ0 r (l.map fun P => T.ξAnn P.1).prod =
      (l.map fun P => max (T.ptRad P.1) (r : ℝ)).prod := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«annNorm_list_prod_ξAnn» := P2M_GroundTheory_PAdicHodge_TeichLift_annNorm_list_prod__Ann_fee80aa6ab40
