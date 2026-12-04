-- Prove2me | Theorems.hex_fd.hex_8b.Thm_Formalism_L2_SG_Pf_KppFrameW_entry
-- name    : Formalism.L2.SG.Pf.KppFrameW.entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:13:14.359159+00:00
-- url     : https://prove2.me/theorems/fd8be21a-4814-51f0-9d35-cad8ca59bfee
-- title:
--   Kpp Frame W: entry
-- statement:
--   The Kpp Frame W construction uses the entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L274-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppFrameW.lean#L274-L282

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}

theorem Formalism.L2.SG.Pf.KppFrameW.entry [NeZero p] {fr frd : Fin m → Fin I.n → I.E ⊗[I.F] Af I.F} (hfrd : ∀ i, frd i ∈ I.Lf)
    {c : Fin m → Fin I.n → I.E} (hcL : ∀ j, c j ∈ I.L) (hc : ∀ j, fr j - iv I (c j) ∈ Lq I w)
    (hg : GramW w (fun j => iv I (c j)) frd) {x : I.Gf} (hx : x ∈ I.Kset) {N : Matrix (Fin m) (Fin m) (ZMod p)}
    (hN : RedMatB I w p c x N) (i j : Fin m) :
    CongW (w := w) p (hhat I (frd i) (I.fmat x *ᵥ fr j)) (N i j) := by sorry
