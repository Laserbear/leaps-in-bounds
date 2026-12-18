import BookExtension.QuadraticRatioData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowRatioLoc2 : List (Cap × ℕ) := [
    (⟨0, 2, 3771381408⟩, 0x7f567ffb805e7fe480397ff480058005),
    (⟨1, 2, 859169367⟩, 0x7cae7f337f5c7f7a7f5c7f7a81288093),
    (⟨1, 2, 2160274258⟩, 0x7fb87f9c7fd07fe67fd07fe680648020),
    (⟨1, 2, 75833318752⟩, 0x80647ff3802a8002802a80027ff97ff2),
    (⟨1, 2, 212359910931⟩, 0x7f9c7ffc80018005800180057ffc7fff),
    (⟨1, 2, 2065079287031⟩, 0x80647fff80067ffe80067ffe80027ffd),
    (⟨1, 2, 3277319672⟩, 0x80507f9c7fb980087fb9800880418012),
    (⟨0, 2, 1160845930990⟩, 0x7f9c7fff802e7ffb80067ffe80018001),
    (⟨1, 2, 214526704906⟩, 0x8064800980067ffb80067ffb80007ffe),
    (⟨1, 2, 45729129750⟩, 0x7f9c80207ff3800b7ff3800b7fe77ffd),
    (⟨1, 2, 2267700595⟩, 0x81f4802c7fee7ff67fee7ff67ffd7ffb),
    (⟨0, 2, 12473309110⟩, 0x7e0c7fed81cf7fda800f7fe780138009),
    (⟨1, 2, 21083071925⟩, 0x7e0c7fa1803b802e803b802e7fe97fe8),
    (⟨1, 2, 34815493828⟩, 0x81f47fc1802d7fea802d7fea80317ff6),
    (⟨0, 2, 89090307189⟩, 0x81f480027fc380197fc880047ffe7ff8),
    (⟨1, 2, 3278812660⟩, 0x7e0c80117f8c804b7f8c804b7fbc8005),
    (⟨1, 2, 22737967473⟩, 0x7e0c7fe77fec80047fec8004800d800f),
    (⟨0, 2, 19826259248⟩, 0x7e40800d81f47ff2800c7ffa7ff38000)]

def chunkRatioLoc20 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 2) rowRatioLoc2 x y z).lo)

def chunkRatioLoc21 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 2) rowRatioLoc2 x y z).mid)

def chunkRatioLoc22 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 2) rowRatioLoc2 x y z).hi)

end BookExtension.Flags
