-- Prove2me | Theorems.hex_e1.hex_f3.Thm_GlobalTheory_Mem_Col2_firstCoupledKernel_eq_columnChainDatum
-- name    : GlobalTheory.Mem.Col2.firstCoupledKernel_eq_columnChainDatum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:57:08.007471+00:00
-- url     : https://prove2.me/theorems/e1f3f012-41bb-5be6-8fdb-d8000d8c5311
-- title:
--   Col2: first Coupled Kernel eq column Chain Datum
-- statement:
--   The Col2 construction uses the first Coupled Kernel eq column Chain Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/XiAtPenultimateEqXiCpl1.lean#L306-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/XiAtPenultimateEqXiCpl1.lean#L306-L310

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable (A : Amb X)
variable {u : Pr.Word} {n : ℕ} (T : ChTh W sel mu u n)

theorem GlobalTheory.Mem.Col2.firstCoupledKernel_eq_columnChainDatum (h : n + 2 = R.m) (al : L.β n) (b' : Idx sel mu L (n + 1)) (p : PtAt R sel mu cst u n)
    (p' : PtAt R sel mu cst u (n + 1)) : cp1K W Ch sel mu cst L T al p.1.1 p'.1.1 p'.1.2 =
      kerOf (T.th n) (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) p.1.1.deco.1.N (frsF sel mu p.1.1) p'.1.1.deco.1.N
        (frsF sel mu p'.1.1) (xiAt Ch sel mu cst L u n (Idx.of al (by omega)) b' p p') := by sorry
