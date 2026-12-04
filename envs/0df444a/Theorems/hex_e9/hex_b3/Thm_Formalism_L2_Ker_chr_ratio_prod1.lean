-- Prove2me | Theorems.hex_e9.hex_b3.Thm_Formalism_L2_Ker_chr_ratio_prod1
-- name    : Formalism.L2.Ker.chr_ratio_prod1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:14.970951+00:00
-- url     : https://prove2.me/theorems/e9b3134c-73d1-5b34-af59-aaa53fb98871
-- title:
--   Ker: chr ratio prod1
-- statement:
--   The Ker construction uses the chr ratio prod1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ModulusDivPrimePowIntegralBad.lean#L186-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ModulusDivPrimePowIntegralBad.lean#L186-L196

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_04.hex_38.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ModulusDivPrimePowIntegralBad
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
  {u : Pr.Word}

theorem Formalism.L2.Ker.chr_ratio_prod1 (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {n n' : ℕ} (Λ : LevFam X.E X.K n Pr.vGs) (Λ' : LevFam X.E X.K n' Pr.vGs)
    (x : ↥Λ.grp) (x' : ↥Λ'.grp) :
    (((Λ'.chr x' * (Λ.chr x)⁻¹ : X.Kˣ)) : X.K) =
      ∏ P : rowSG Pr sel mu,
        (((Λ' ⟨P.1, mem_good_primes_of_no_exceptional sel mu hQ P⟩).lam ⟨(x' : GLG X.E n' Pr.vGs) ⟨P.1, mem_good_primes_of_no_exceptional sel mu hQ P⟩, x'.2 _ (Set.mem_univ _)⟩ : X.Kˣ) : X.K) *
          ((((Λ ⟨P.1, mem_good_primes_of_no_exceptional sel mu hQ P⟩).lam ⟨(x : GLG X.E n Pr.vGs) ⟨P.1, mem_good_primes_of_no_exceptional sel mu hQ P⟩, x.2 _ (Set.mem_univ _)⟩)⁻¹ : X.Kˣ) : X.K) := by sorry
