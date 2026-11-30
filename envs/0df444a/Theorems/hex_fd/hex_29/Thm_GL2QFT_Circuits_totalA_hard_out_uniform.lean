-- Prove2me | Theorems.hex_fd.hex_29.Thm_GL2QFT_Circuits_totalA_hard_out_uniform
-- name    : GL2QFT.Circuits.totalA_hard_out_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T19:59:22.977676+00:00
-- url     : https://prove2.me/theorems/fd296233-2ca1-5b24-9a4a-cbf79822f2fb
-- title:
--   Uniform reversible output routing for the hard block of totalA
-- statement:
--   For $q > 2$, there is a uniform polynomial-size reversible Clifford+T circuit implementing the injective output routing permutation $(\gamma, \mu) \mapsto (\rho_\gamma, \mu, \rho_\gamma) \in \mathrm{OutRegHard}(D)$ from `D.gammaIrrCode` to `outCodeA`.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.13 / Lemma 6.23

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem totalA_hard_out_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => D.gammaIrrCode)
      (fun D (y : OutRegHard D) => outCodeA D y.1)
      (fun D => permMat fun p : D.Lab × D.Irr => (⟨(.inr p.1, p.2, .inr p.1), rfl⟩ : OutRegHard D)) := by sorry

end Circuits
end GL2QFT
