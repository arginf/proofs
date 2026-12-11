import Theorems.«60».«601af20bb069c8960e00».Statement
import Theorems.«4a».«4a5c2c0e59c503d3470e».attempts.«e6».«e69d207c0309d89c4b9d».Attempt

namespace Theorems.«601af20bb069c8960e00».Attempt_7d3c86dcd68f2d98e54a

end Theorems.«601af20bb069c8960e00».Attempt_7d3c86dcd68f2d98e54a

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section

noncomputable section
namespace GKDivisor

theorem heightOne_under {S R : Type*} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [IsNoetherianRing S] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra S R] [FaithfulSMul S R] [Algebra.IsIntegral S R]
    (P : Ideal R) [P.IsPrime] (h : P.height = 1) : (P.under S).height = 1 := by
  have hn := P.under_ne_bot S (Ideal.ne_bot_of_height_eq_one h)
  apply le_antisymm
  · rw [← h, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under S) P]
    exact le_self_add
  · exact Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn)
end GKDivisor

end
end
end

namespace Theorems.«601af20bb069c8960e00».Attempt_7d3c86dcd68f2d98e54a

theorem proof : Theorems.«601af20bb069c8960e00».statement := @GKDivisor.heightOne_under

end Theorems.«601af20bb069c8960e00».Attempt_7d3c86dcd68f2d98e54a
