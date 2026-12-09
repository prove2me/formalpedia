-- Prove2me | Theorems.hex_e6.hex_3a.Thm_Formalism_L2_Ker_frsF_smulQ
-- name    : Formalism.L2.Ker.frsF_smulQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T17:41:46.118807+00:00
-- url     : https://prove2.me/theorems/e63a40cd-c46b-5f31-97fa-9ef7255e73be
-- title:
--   Ker: frs F smul Q
-- statement:
--   The Ker construction uses the frs F smul Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L726-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L726-L740

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
open Classical

theorem Formalism.L2.Ker.frsF_smulQ {j : ℕ} (p : ChPt (R := R) sel mu u j)
    (Λ : LevFam X.E X.K (R.N j) Pr.vGs) (Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
    (g : FrmG Λ Θ) (w : rowSG Pr sel mu) :
    ∃ κ : ↥(GLint X.E (R.N j) w.1), frsF sel mu (g • p) w = g.1.1 * frsF sel mu p w * κ.1 ∧
      (∀ hw : w.1 ∈ Pr.vGs, ∀ x ∈ stdAt X.E (R.N j) w.1, redV w.1 (κ.1 x) =
        (((g.2.1 : GLG X.E (R.N j) Pr.vGs) ⟨w.1, hw⟩)⁻¹ : GL _ _).1.mulVec (redV w.1 x)) ∧
      ∀ hw : w.1 ∉ Pr.vGs, κ = ((g.2.2 : GLQ X.E (R.N j) (QE sel (mu : Chr X.F X.E X.K))) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩)⁻¹ := by sorry
