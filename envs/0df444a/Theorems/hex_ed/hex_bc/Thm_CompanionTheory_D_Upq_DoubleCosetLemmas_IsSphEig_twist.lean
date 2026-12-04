-- Prove2me | Theorems.hex_ed.hex_bc.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IsSphEig_twist
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.IsSphEig.twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:14.784181+00:00
-- url     : https://prove2.me/theorems/edbc9cd3-c036-5f9e-9c8e-25bb9948f7c3
-- title:
--   Is Sph Eig: twist
-- statement:
--   The Is Sph Eig construction uses the twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L74-L83

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ν : (Cv v)ˣ →* ℂˣ} {z : ℂˣ}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.IsSphEig.twist (hν : ¬ IsRam v ν)
    (hz : ∀ ϖ : (Cv v)ˣ, IsUnifV K v (ϖ : Cv v) → ν ϖ = z) {B : Multiset ℂˣ}
    {m : GL (Fin n) (Cv v)} {lam : ℂ} (h : IsSphEig v B m lam) :
    IsSphEig v (B.map (z * ·)) m (((ν (GeneralLinearGroup.det m) : ℂˣ) : ℂ) * lam) := by sorry
