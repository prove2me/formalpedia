-- Prove2me | Theorems.hex_ec.hex_b4.Thm_PositivityTheory_RgUd_T_Alg_Iso2_proj_of_mem
-- name    : PositivityTheory.RgUd.T.Alg.Iso2.proj_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:58.966139+00:00
-- url     : https://prove2.me/theorems/ecb495e3-0a72-5bf2-b91f-7605bc4d2c44
-- title:
--   Iso2: proj of mem
-- statement:
--   The Iso2 construction uses the proj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/RestrictionHomomorphisms/ResHomApply.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/RestrictionHomomorphisms/ResHomApply.lean#L61-L69

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Iso2
open Module
variable {k : Type} [Field k] [CharZero k]

theorem PositivityTheory.RgUd.T.Alg.Iso2.proj_of_mem {n : ℕ} {R : Type} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] Module.End k (Fin n → k))
    {ι : Type} [DecidableEq ι] (e : ι → R) (he : ∀ I J, e I * e J = if I = J then e I else 0) (I J : ι)
    (x : Fin n → k) (hx : x ∈ LinearMap.range (ρ (e I))) : ρ (e J) x = if I = J then x else 0 := by sorry
