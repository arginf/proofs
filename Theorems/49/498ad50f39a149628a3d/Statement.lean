import CslibFrontier.Crypto.Computational.OneWayToPRG

namespace Theorems.«498ad50f39a149628a3d»

def statement : Prop :=
  ∃ g : List Bool → List Bool, Cslib.Crypto.PseudorandomGenerator g (fun n => n + 1)

end Theorems.«498ad50f39a149628a3d»
