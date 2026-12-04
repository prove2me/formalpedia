-- Prove2me | Theorems.hex_dc.hex_19.Thm_GlobalTheory_UnipVol_intOff_volN_Cbe
-- name    : GlobalTheory.UnipVol.intOff_volN_Cbe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:38.85379+00:00
-- url     : https://prove2.me/theorems/dc1970a1-0756-5bd2-b865-876e66dd3f39
-- title:
--   Unip Vol: int Off vol N Cbe
-- statement:
--   The Unip Vol construction uses the int Off vol N Cbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L266-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L266-L268

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol

theorem GlobalTheory.UnipVol.intOff_volN_Cbe : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ∀ u μ (i : ℕ) (P : rowSG t.Pr t.sel (t.tup μ)) (h : AutY t.X D.R (i + 1)), IntOff (t.O u μ).S (t.seam.σ₀ (Loc.volN t.X.K (Loc.Cbe (Jat (Pr := t.Pr) (t.cst μ).sharp (i + 1) P.1) h) (Loc.N1 t.X.E (D.R.N (i + 1)) (cOf D.R (i + 1)) ⊓ stabL t.X.E _ (lamYat (Pr := t.Pr) (i + 1) P.1)))⁻¹) := by sorry
