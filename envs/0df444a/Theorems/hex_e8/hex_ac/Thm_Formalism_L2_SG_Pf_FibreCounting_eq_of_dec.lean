-- Prove2me | Theorems.hex_e8.hex_ac.Thm_Formalism_L2_SG_Pf_FibreCounting_eq_of_dec
-- name    : Formalism.L2.SG.Pf.FibreCounting.eq_of_dec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:47:48.119086+00:00
-- url     : https://prove2.me/theorems/e8ac6e84-5ca8-5be9-a416-3a10686d5933
-- title:
--   Fibre Counting: eq of dec
-- statement:
--   The Fibre Counting construction uses the eq of dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L152-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L152-L176

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.FibreCounting.eq_of_dec {s₀ s s' : TT Y u u'} (h : s₀.toTerm = s.toTerm) (h' : s₀.toTerm = s'.toTerm)
    {n n' ν ν' c c' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NLam s₀.lam (lf D (X.Fu u))) (hn' : n' ∈ NLam s₀.lam (lf D (X.Fu u)))
    (hν : ν ∈ NLam s₀.lam' (lf D (X.Fu u'))) (hν' : ν' ∈ NLam s₀.lam' (lf D (X.Fu u')))
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hc' : c' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hg : Formalism.HermitianLatticesTheory.gmap c s₀.lam' = s₀.lam') (hg' : Formalism.HermitianLatticesTheory.gmap c' s₀.lam' = s₀.lam')
    (hfix : ∀ a, c ((X.Fu u').fvec a) = (X.Fu u').fvec a) (hfix' : ∀ a, c' ((X.Fu u').fvec a) = (X.Fu u').fvec a)
    (he : s.lin = n * s₀.lin * ν * c) (he' : s'.lin = n' * s₀.lin * ν' * c')
    (hq : ∀ y ∈ perpS (VS D) (X.Fu u').X, c y - c' y ∈ (X.Fu u').X) : s = s' := by sorry
