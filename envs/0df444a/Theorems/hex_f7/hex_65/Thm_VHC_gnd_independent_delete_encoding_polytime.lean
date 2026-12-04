-- Prove2me | Theorems.hex_f7.hex_65.Thm_VHC_gnd_independent_delete_encoding_polytime
-- name    : VHC.gnd_independent_delete_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T02:34:59.599706+00:00
-- url     : https://prove2.me/theorems/f76562c3-e94a-5399-819d-df35c138eafe
-- title:
--   The complement-and-join graph reduction is polynomial-time on unary codes
-- statement:
--   A clocked Cook transducer emits the complement-and-join graph of the generalized node deletion reduction on legal input codes and emits the empty word on malformed strings. The zero threshold uses the number of distinct listed vertices.
-- source:
--   Encoding lemma for the reduction proved in VHC.gnd_independent_delete_correct, used in the hardness branch of VHC.is_member_delete.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open VHC

namespace VHC
theorem gnd_independent_delete_encoding_polytime :
    ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ (V : List ℕ) (E : List (ℕ × ℕ)) (k l : ℕ), f (Code.code (V,E,k,l)) = Code.code (if E.all (fun e => decide (e.1≠e.2)) then
       if l=0 then (if V.toFinset.card≤k then ([0],[],0,0) else ([],[],0,0))
       else let offset := V.sum+1
            let T := List.range' offset l
            let comp := (V.product V).filter (fun (a,b) => a≠b ∧ (a,b)∉E ∧ (b,a)∉E)
            (V++T,comp ++ V.product T,k,offset)
     else ([],[],0,0))) ∧
      ∀ s, (¬ ∃ x : List ℕ × List (ℕ × ℕ) × ℕ × ℕ, s=Code.code x) → f s=[] := by sorry
end VHC
