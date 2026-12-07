-- Prove2me | Theorems.hex_fb.hex_06.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_map_c1a6b63cea7b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_map_c1a6b63cea7b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:11.089098+00:00
-- url     : https://prove2.me/theorems/fb06f890-1d87-59da-a84f-a522c63e6530
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T map c1a6b63cea7b: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T map c1a6b63cea7b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T map c1a6b63cea7b construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm c T map c1a6b63cea7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L141-L144

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Mem_CovolTransport_cT_map
import Theorems.hex_cf.hex_a1.Thm_GlobalTheory_Mem_InfGroup_cT_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_UnitaryGlue_cT_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_map_c1a6b63cea7b {a b : Type} (M : Matrix a b E) :
    Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (M.map (inclR (F := F) (AF F))) =
      (Formalism.UG.cT (σ : E →+* E) M).map (inclR (F := F) (AF F)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«cT_map» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_map_c1a6b63cea7b
