-- Prove2me | Theorems.hex_e1.hex_20.Thm_P2M_Formalism_L2_Pj_LiftModel_hd_mul_e__667be2675e64
-- name    : P2M_Formalism_L2_Pj_LiftModel_hd_mul_e__667be2675e64
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:25.762127+00:00
-- url     : https://prove2.me/theorems/e12053f6-f9a3-55c4-a2cb-54a8b8e9094a
-- title:
--   P2 M Formalism L2 Pj Lift Model hd mul e  667be2675e64: P2 M Formalism L2 Pj Lift Model hd mul e  667be2675e64
-- statement:
--   The P2 M Formalism L2 Pj Lift Model hd mul e  667be2675e64 construction uses the P2 M Formalism L2 Pj Lift Model hd mul e  667be2675e64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftSec.lean#L146-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftSec.lean#L146-L157

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} {hs : ∀ ζ, SecPt ζ (y ζ)} {g0 : B.Cusp j wF} {T : ℕ}
open Formalism.L2.Pj.LiftModel
variable (M : LiftModel G la y hs g0 T)

theorem P2M_Formalism_L2_Pj_LiftModel_hd_mul_e__667be2675e64 (β : Idx D j G.N →₀ ℕ) (r : M.Λ) : M.hd β (r * M.e') = M.hd β r * M.e' := by sorry

alias «Formalism».«L2».«Pj».«LiftModel».«hd_mul_e'» := P2M_Formalism_L2_Pj_LiftModel_hd_mul_e__667be2675e64
