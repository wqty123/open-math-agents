import BitplaneFixedColoringReflection

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace BPRealBatch64

open BitplaneFixedColoringReflection E19Split E19AtomicMask BitplaneCompare4

def widthB : Nat := 64
def large0 : List Nat := [0x7,0x38,0xc1,0x308,0x411,0x809]
def large1 : List Nat := [0x7,0x38,0x4a,0x1c0,0x601,0x809]
def large2 : List Nat := [0x7,0x38,0xc1,0x308,0x412,0x809]
def large3 : List Nat := [0x7,0x38,0xc1,0x308,0x442,0x809]
def large4 : List Nat := [0x7,0x38,0xc1,0x301,0xc01,0x1009]
def large5 : List Nat := [0x7,0x38,0xc1,0x308,0xc01,0x1009]
def large6 : List Nat := [0x7,0x38,0x1c0,0x601,0x80a,0x1009]
def large7 : List Nat := [0x7,0x38,0x51,0x1c0,0x601,0x809]
def large8 : List Nat := [0x7,0x38,0x51,0x1c0,0x601,0x80a]
def large9 : List Nat := [0x7,0x38,0x49,0x91,0x1c0,0xe00]
def large10 : List Nat := [0x7,0x38,0xc1,0x301,0x409,0x811]
def large11 : List Nat := [0x7,0x38,0x1c0,0x601,0x811,0x1808]
def large12 : List Nat := [0x7,0x38,0xc1,0x308,0x412,0x901]
def large13 : List Nat := [0x7,0x19,0x61,0x181,0x601,0x1801]
def large14 : List Nat := [0x7,0x38,0x1c0,0x601,0x80a,0x1801]
def large15 : List Nat := [0x7,0x38,0x4a,0xc1,0x308,0xc01]
def large16 : List Nat := [0x7,0x38,0x8a,0x1c0,0x601,0x848]
def large17 : List Nat := [0x7,0x38,0xc1,0x308,0x411,0x80a]
def large18 : List Nat := [0x7,0x38,0xc1,0x308,0xc01,0x100a]
def large19 : List Nat := [0x7,0x38,0x52,0x1c0,0xe00,0x1009]
def large20 : List Nat := [0x7,0x38,0x49,0x92,0x1c0,0xe00]
def large21 : List Nat := [0x7,0x38,0x1c0,0x601,0x812,0x848]
def large22 : List Nat := [0x7,0x38,0x1c0,0xe00,0x1009,0x1042]
def large23 : List Nat := [0x7,0x38,0x1c0,0x601,0x80a,0x1042]
def large24 : List Nat := [0x7,0x38,0x1c0,0x601,0x848,0x1202]
def large25 : List Nat := [0x7,0x38,0x1c0,0x601,0xa02,0xc04]
def large26 : List Nat := [0x7,0x38,0xc1,0x308,0x442,0x1808]
def large27 : List Nat := [0x7,0x38,0x1c0,0x601,0x848,0x890]
def large28 : List Nat := [0x7,0x38,0x1c0,0xe00,0x1009,0x1240]
def large29 : List Nat := [0x7,0x38,0x49,0x1c0,0x601,0x891]
def large30 : List Nat := [0x7,0x38,0xc1,0x301,0x409,0x1811]
def large31 : List Nat := [0x7,0x38,0x1c0,0x209,0x242,0xc41]
def large32 : List Nat := [0x7,0x38,0xc1,0x308,0x412,0xd01]
def large33 : List Nat := [0x7,0x38,0xc1,0x109,0x211,0x1c01]
def large34 : List Nat := [0x7,0x38,0xc1,0x308,0x442,0x1c01]
def large35 : List Nat := [0x7,0x38,0xc1,0x111,0x308,0xc0a]
def large36 : List Nat := [0x7,0x38,0xc1,0x111,0x308,0xc12]
def large37 : List Nat := [0x7,0x38,0x1c0,0x601,0x809,0xa42]
def large38 : List Nat := [0x7,0x38,0xc1,0x10a,0x301,0xc42]
def large39 : List Nat := [0x7,0x38,0xc1,0x109,0x211,0xd02]
def large40 : List Nat := [0x7,0x38,0x52,0x1c0,0x209,0xe02]
def large41 : List Nat := [0x7,0x38,0xc1,0x308,0x409,0x1c02]
def large42 : List Nat := [0x7,0x38,0x52,0x1c0,0x209,0x1c02]
def large43 : List Nat := [0x7,0x38,0xc1,0x308,0x412,0x864]
def large44 : List Nat := [0x7,0x38,0xc1,0x10a,0x301,0xc44]
def large45 : List Nat := [0x7,0x38,0xc1,0x142,0x209,0xe04]
def large46 : List Nat := [0x7,0x38,0x49,0x92,0x1c0,0xe04]
def large47 : List Nat := [0x7,0x38,0xc1,0x10a,0x301,0x1c08]
def large48 : List Nat := [0x7,0x38,0xc1,0x10a,0x350,0xe01]
def large49 : List Nat := [0x7,0x38,0xc1,0x308,0x412,0xd40]
def large50 : List Nat := [0x7,0x38,0x52,0x1c0,0x209,0xe40]
def large51 : List Nat := [0x7,0x38,0xc1,0x109,0x211,0xf00]
def large52 : List Nat := [0x7,0x38,0x49,0x1c0,0x601,0xa02,0xc04]
def large53 : List Nat := [0x7,0x38,0x89,0x1c0,0x20a,0x601,0x841]
def large54 : List Nat := [0x7,0x38,0x54,0x89,0x1c0,0x601,0x80a]
def large55 : List Nat := [0x7,0x38,0x8a,0x109,0x1c0,0x601,0x848]
def large56 : List Nat := [0x7,0x38,0xc1,0x308,0x409,0x442,0x1808]
def large57 : List Nat := [0x7,0x38,0xc1,0x111,0x308,0x442,0x809]
def large58 : List Nat := [0x7,0x38,0xc1,0x10a,0x250,0x421,0x809]
def large59 : List Nat := [0x7,0x38,0x4a,0xc1,0x308,0x411,0x809]
def large60 : List Nat := [0x7,0x38,0x8c,0xc1,0x308,0x442,0x809]
def large61 : List Nat := [0x7,0x38,0x1c0,0x601,0x809,0xa02,0xc04]
def large62 : List Nat := [0x7,0x38,0xc1,0x308,0x412,0x540,0x809]
def large63 : List Nat := [0x7,0x38,0x1c0,0x601,0x80a,0x841,0x1009]

def packed0 : Nat := 0x5260414850a1b90c30b2037426c1b20a17906070024007b86a3594c90a8c57b6108007b00a000000000933602
def packed1 : Nat := 0x6a57202a1b4c30008c900948502b50419b708074c10003b2c7951a0c7b8350a6001000573c800000000966234
def packed2 : Nat := 0x70b317b9201c583539c7086c2a04a804c260c0300480064a08b2579420b690307020694001300000000015abc
def packed3 : Nat := 0x1a943ccb7032b500c02a0873a5966518374090400a700ba608c942576094800b105007200b9000000008561c3
def packed4 : Nat := 0x5200414850a1b90c30b2037426c1b2ca17900a75924007b86a3594c90a8c57b6100000000a500000000893602
def packed5 : Nat := 0x5200414850a1b90c30b2037426c1b2ca17900a70024007b86a3594c90a8c57b6100007b00a500000000893602
def packed6 : Nat := 0x705160492391780c4ab005a347c28067a250009a05800a289c4703660458039c0008005a069000000002bc611
def packed7 : Nat := 0x308b60c742a52002a75004c9786b72cab90050a897c0061b9a802531964538a0b090000b05000000000411317
def packed8 : Nat := 0x308b60c742a52002a75004c9786b72cab90050a897c0061b9a802531064538a00094000b05060000000b11317
def packed9 : Nat := 0xb90a007312c86701a890040bc913842300703cab800006201b358c709785ac261051c0a007000000000549254
def packed10 : Nat := 0xc45a9b32038706498170a21705660a391209106c4500165b49a3c27cb4a23958020000004000000000738bb0
def packed11 : Nat := 0xa57202a1b4c30008c900948502b50419b700074c1a003b2c7951a0c7b8351a6901000573c0b0000000606634
def packed12 : Nat := 0x1048cb2050b21933761807ba5c80c30a4050487005a005983a6b27c6a04b7c300090c70006b30000000026411
def packed13 : Nat := 0x3a600c6b1938b0827a305c470a071692cb807c2854102914a7635b180396524a000000000000000000b5493c
def packed14 : Nat := 0xa57202a1b4c30008c900948502b50419b708074c1a003b2c7951a0c0b8351a6000000573c8b0000000196634
def packed15 : Nat := 0x5200414850a1b90c30b2037426c1b2ca17906a70020007b86a3594c90a8c50b6008007b00a500000000936481
def packed16 : Nat := 0x74859090aba1bc0b0c0006a78c0104126780c00150000263489a5cb15237094b008c00123b540000000264630
def packed17 : Nat := 0x13579b8ac0ac15668a120b026795460c02b090000730002489b7c5a509013c4a00240ab0010c0000000b74086
def packed18 : Nat := 0x5200414850a1b90c30b2037426c1b2ca17900a70024007b86a3594c00a8c57b6008007b00a500000000993681
def packed19 : Nat := 0xc9020070a34a70081b40006391b2396c41000306b8c005b81637c29b417c905020074a2c38b00000000155a70
def packed20 : Nat := 0xb90a007312c86701a890040bc913842300703cab800006201b358c7097850c201051c0a207b0000000054a654
def packed21 : Nat := 0x6807c0b35405760903200a24379540ba13c050cb2400038a902bc672098c1ab060c4009b78230000000171805
def packed22 : Nat := 0xc50b0036c514a300b4a0069280b525b497100706b93007a391c64020392750a680006c42973000000000a18cb
def packed23 : Nat := 0x90b860759464830004c00a8c76511c3ba950c019873003150cb72640072100480042000c83750000000baa209
def packed24 : Nat := 0x74809090aba1bc0b0c0006a78c0104126780c00156000263489a5cb05207894ba08c00123b540000000326430
def packed25 : Nat := 0x1a0b008623751209734006401bacca67435053c0a9b00000854639220907685b40420098a7060000000bc5081
def packed26 : Nat := 0x260414850a1b90c30b2037426c1b2ca17900070024007b86a3594c9008c50b6108c97b00a5000000005a3682
def packed27 : Nat := 0x1a8b908623701209034006401bacc067405050c0a90000b78546392209a7685b40420098a7060000000375081
def packed28 : Nat := 0xc0000047828bc600890003671b2c145c90a00560a1b00b1296a7534a018596423009a41520b0000000057338c
def packed29 : Nat := 0x187cb054b240a10329000a9370cb9026c0a00c6a32000ba4810c6597604a98215060009001000000000856743
def packed30 : Nat := 0x260414850a1b90c30b2037426c100ca17906a05924007b86a3594c90a8c57b6100000000a000000000573602
def packed31 : Nat := 0xca0875ba866531050000010b9c76320b198098607210021ca08735b43102a0570070005008a000000009c3446
def packed32 : Nat := 0x13079b8000ac15668a120b026795460c02b09b000730002489b7c5a570013c4020200a00017c0000000594086
def packed33 : Nat := 0x8cb2650b21933761807ba5c80c3204050487205a005983a6b27c6a94b7c3800000000060000000000a9411
def packed34 : Nat := 0x8134ac05b0a6a302b0c57401628a734906c1008000702c89136a06051209c300006200a0400000009497bb
def packed35 : Nat := 0xb30605c6b0938b4827a305c470a971690cb00000054002914a7635b10039652400a49c000b060000000a12180
def packed36 : Nat := 0x5200414850a1b90c30b2037426c1b00a07906a70024007b86a3594c9008c57b0108c97000a000000000631652
def packed37 : Nat := 0x6a57002a1b4c30000c000948502b50419b708074c1a003b2c7951a0c0b0350a6901000573c800000000826634
def packed38 : Nat := 0x5200414850a1b90c00b2037426c1b2ca17906a75024007b86a3594c9008050b6008c90000a500000000073681
def packed39 : Nat := 0x1008cb2000b21933761807ba5c80c3204050487205a005983a6b27c600407c380090c000060000000005ab411
def packed40 : Nat := 0x300b00c742a52002a75004c9786b72cab90050a097c0061b9a802531000530a0b094100b35800000000861417
def packed41 : Nat := 0x78101709a35b34ac50ab46c8245b0629012000c6008924a6071b000b407185067028005c00000000c09133
def packed42 : Nat := 0x730952c3c96062c900c8524b12b85710051b0a4700841b07a36900046009020b7403a06900000000a88305
def packed43 : Nat := 0x8204290b50ca46270c1a050ac870b905108064b0083009013cb00a51c0843b90a0318a600b4c0000000667520
def packed44 : Nat := 0xa004c2725019c365007a0947b18c6148b5903b1502600b0003a052c836a07b2c00c7a000063000000008944a1
def packed45 : Nat := 0x90500c62bb51a44b73003a6298129518700a40032800100076cba571a60c043b082b010054000000008759c0
def packed46 : Nat := 0xb60c00361703b407a5b0058390a414c590009c70410004000c931a52506a01c030a081520730000000028762b
def packed47 : Nat := 0x4a35b406c59a928c00c5b2347817bc030000507a00b4a123695ca390025840039200001a40000000061b67
def packed48 : Nat := 0x380b0015a026b146a20009058bc3a1600000591408c00049c237ab67b360a14500400060012a0000000790578
def packed49 : Nat := 0x2a05729000c194810060046190358a004790794006800b0837ac265680b257a0003508c007ba0000000b312c1
def packed50 : Nat := 0x3107005970486c020000090b421cb20643000420653006a81cb93578ca31005090a1c032079000000005ba784
def packed51 : Nat := 0x70040050006c59a928c00c5b23478170c030281507a00b4a123695ca39012584b0392000010000000006a4b67
def packed52 : Nat := 0x180c0054b243a10329000a9370cb9826cba00c6a32000b00810c6597000a98215065009801000000007b46743
def packed53 : Nat := 0xca9870ba866531050200010b9c76320b198098607010021ca08735b43102a9570070005008a0000000b4c4046
def packed54 : Nat := 0x150080837294830726100a594c0b4c3b6700302a50400c7b6120309b0a501c29002a004036000000006cab518
def packed55 : Nat := 0x1357908ac3ac15060a100b026795468c02b090040000002489b7c5a579010c4a0024000091700000008b45633
def packed56 : Nat := 0x260414850a1b90c30b2037426c1b2ca17900000024007b86a3594c9008c50b6108c07b00a500000005793602
def packed57 : Nat := 0xb3a605c6b0938b4820a305c470a971690cb000c0054002914a7635b180396024a0a09c000b000000007712180
def packed58 : Nat := 0xc45a9b32838706498070a2070566ba09100900604500165b49a3c27cb40239500200c5000000000007121b88
def packed59 : Nat := 0x1048cb2650b21933761807ba5c80c30a40504070050005983a6b27c6a94b70380090071006000000008204210
def packed60 : Nat := 0x3c05629a60bc815670900895b24c784a13b0401000800ab704013200103790652010b48007600000005ac260c
def packed61 : Nat := 0x1a0b008623751209734006401bacca67435050c0a9b00000854639220907685b40400098a700000000bc35081
def packed62 : Nat := 0xa40c82620073a5c950700b7193465103ab00306009b002b5078ac64840601350a0003b500a40000000c871229
def packed63 : Nat := 0x6a57202a1b4c30000c900948502b50419b700074c1a003b2c7951a0c0b8351a6000000570c80000000b396634

def objPlanes : List (List Nat) := [[0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x2000,0x0,0x0,0xffffffffffffffff,0xffffffffffffffff,0xffffffffffffdfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x473bfadf641637bd,0x884050000098002,0x1040000000000000,0x18b0400020118202,0x44050000080180,0x2000,0xef5ffffffffeffff,0xf7abbaffdfe75c7d,0xa00000209be04840,0x0,0x0,0x0,0x0],[0xbac800bacba0ee50,0x401f04000100000,0x0,0x45cb9ac78406102d,0x200401800100200,0x0,0x1834250020098182,0x187445002019a382,0x47bfbfdf640f35bf,0xe1020a25dfe65c7d,0xa00000201be04840,0x10400000,0x0],[0x211cb7e270472db3,0xc022080586a0504c,0x0,0xbb24273859c0c440,0x440b088300221805,0x0,0x4c140048d100208,0xc0400000100200,0x1ac1d05800108200,0x1e3db5daa209a182,0x41120a05640f35bf,0xa00000200bac4870,0x10400000],[0x8ce10007e008f4ff,0x331007f801c60100,0x780002000000,0x8008042f09ff,0x800001068000400,0x400080000000000,0xd306186090e10000,0x28000000,0x400a008100001000,0x20fd612011100200,0x5feff7df82108200,0xa01fffffee33ff8f,0x860655cc6870],[0xde20000000000000,0x40000000000000,0x2010000000000000,0xdfc0000000000000,0x0,0x0,0xa0000000000000,0x0,0x0,0x0,0x2010000000000000,0x7ff0000000000000,0x8100000000000000],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x3985d0fa7d900,0x0,0x0,0x3985d0fa7d900,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0xf5f7ff659ffdd07e,0x0,0x0,0x0,0xf5f7ff659ffdd07e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0xfbffffffffffdfff,0x0,0x0,0x0,0x0,0xfbffffffffffdfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x20c405201be94842,0x0,0x0,0x0,0x0,0x0,0x20c405201be94842,0x0,0x0,0x0,0x0,0x0,0x0],[0xa09445209bf949c2,0x0,0x0,0x0,0x0,0x0,0x0,0xa09445209bf949c2,0x0,0x0,0x0,0x0,0x0],[0xfd776f24bfffcbef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfd776f24bfffcbef,0x0,0x0,0x0,0x0],[0x5f024a1d145e922d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5f024a1d145e922d,0x0,0x0,0x0],[0x520efdd81458120c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x520efdd81458120c,0x0,0x0],[0x1deffd81ffb0340,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1deffd81ffb0340,0x0],[0x7ffffff9afb79f8f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7ffffff9afb79f8f],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x731e6fb7ff783ebd,0x0,0x731e6fb7ff783ebd,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xbff9b2eeffc7effb,0x0,0x0,0xbff9b2eeffc7effb,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xffffffffffffffff,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xe4fbda9b7b377ff5,0x0,0x0,0x0,0x0,0xe4fbda9b7b377ff5,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xff7fbfffffeeffff,0x0,0x0,0x0,0x0,0x0,0xff7fbfffffeeffff,0x0,0x0,0x0,0x0,0x0],[0x0,0xfbfe4f3fffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0xfbfe4f3fffffffff,0x0,0x0,0x0,0x0],[0x0,0xdfcffedf7cffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xdfcffedf7cffffff,0x0,0x0,0x0],[0x0,0xacfdf022fbffeff3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xacfdf022fbffeff3,0x0,0x0],[0x0,0x5faff807fd5dbebf,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5faff807fd5dbebf,0x0],[0x0,0xfffff9fffe3bffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfffff9fffe3bffff],[0x0,0x0,0xefffffffffffffff,0xefffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffbfffffffffffff,0x0,0xffbfffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xfffff7ffffffffff,0x0,0x0,0xfffff7ffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffbfe7ffffffffff,0x0,0x0,0x0,0xffbfe7ffffffffff,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xefffffffffffffff,0x0,0x0,0x0,0x0,0xefffffffffffffff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0],[0x0,0x0,0xffff9fffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0xffff9fffffffffff,0x0,0x0,0x0],[0x0,0x0,0xdfef8ffffdffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xdfef8ffffdffffff,0x0,0x0],[0x0,0x0,0xdfef87fffdffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xdfef87fffdffffff,0x0],[0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x2000,0x0,0x2000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xf76fbfffd6ce7dfd,0x0,0x0,0xf76fbfffd6ce7dfd,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xef1ffffffffeffff,0x0,0x0,0x0,0xef1ffffffffeffff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xa0746520fbf96fd2,0x0,0x0,0x0,0x0,0xa0746520fbf96fd2,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xa4d9d0e27bf96fd2,0x0,0x0,0x0,0x0,0x0,0xa4d9d0e27bf96fd2,0x0,0x0,0x0],[0x0,0x0,0x0,0xfeff7df7bffffbff,0x0,0x0,0x0,0x0,0x0,0x0,0xfeff7df7bffffbff,0x0,0x0],[0x0,0x0,0x0,0x3f7fd7f25cb630,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3f7fd7f25cb630,0x0],[0x0,0x0,0x0,0x7eff7fffebb3f78f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7eff7fffebb3f78f],[0x0,0x0,0x0,0x0,0x2000,0x2000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xfbbafafffff7fe7f,0x0,0xfbbafafffff7fe7f,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xffffbfffd7effdff,0x0,0x0,0xffffbfffd7effdff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xfdfeffe7ffffffff,0x0,0x0,0x0,0xfdfeffe7ffffffff,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xfbf6ff7dffffffff,0x0,0x0,0x0,0x0,0xfbf6ff7dffffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xb7fdf7eefffdeffa,0x0,0x0,0x0,0x0,0x0,0xb7fdf7eefffdeffa,0x0,0x0],[0x0,0x0,0x0,0x0,0xffffffef97dff3ff,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffef97dff3ff,0x0],[0x0,0x0,0x0,0x0,0xffffffffbfffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffbfffffff],[0x0,0x0,0x0,0x0,0x0,0xfffff7ffffffdfff,0xfffff7ffffffdfff,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xfbffffffffffffff,0x0,0x0,0x0,0x0,0xfbffffffffffffff,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xfffff7ffffffffff,0x0,0x0,0x0,0x0,0x0,0xfffff7ffffffffff,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x2000,0x2000,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x1f089adf4406b43d,0x0,0x1f089adf4406b43d,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0xfbfaffdf6fffffff,0x0,0x0,0xfbfaffdf6fffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0xacf9efbb7bfffff7,0x0,0x0,0x0,0xacf9efbb7bfffff7,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x7f59e79f76deffff,0x0,0x0,0x0,0x0,0x7f59e79f76deffff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffef3fffff,0x0,0x0,0x0,0x0,0x0,0xffffffffef3fffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5f0bbadf4406943d,0x5f0bbadf4406943d,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0xffffffffffffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0xffffffffffffffff,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffd7ffffff,0x0,0x0,0x0,0xffffffffd7ffffff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0x0,0xffffffffffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa4f465a2bbf96bc2,0xa4f465a2bbf96bc2,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbff5ff7effffffff,0x0,0xbff5ff7effffffff,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfff5ff7effffefff,0x0,0x0,0xfff5ff7effffefff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffffffffff,0x0,0x0,0x0,0xffffffffffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5f029edfc406943d,0x5f029edfc406943d,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xdfe29edfeda7fdff,0x0,0xdfe29edfeda7fdff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffffeeffffff,0x0,0x0,0xffffffffeeffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xdfe008206da37dcf,0xdfe008206da37dcf,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffff79f9ffffffff,0x0,0xffff79f9ffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfeff79f9bbff97ff,0xfeff79f9bbff97ff]]

def colorPlanes : List (List Nat) := [[0x609ad7c62ae491c8,0x1b8c315e44201b9,0x902c852190326b86,0x5441400410c02004],[0x88c103b601197fc6,0xc089da2401096c06,0x3ba010a0580208,0x2606304d1e46840c],[0x65dae0c30002588,0xdd9ec474749d4ff7,0x91d559f6e515d871,0x408a00000682404],[0x65c2ebd6de6c03b5,0x935448e8f594d83b,0xa8b878212b0bf84e,0x44068600900640],[0xe3073059782ee5fd,0x644ea9f25de39443,0x50b0a944fa3b220a,0x916d548386c44070],[0x87970085dfbee703,0x9b9b4c180b832d40,0x236d0a9154100e80,0x70d2372ca286a13b],[0xb730000000000000,0xa670000000000000,0x5750000000000000,0xe8a0000000000000],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0xa05800,0x300080a205900,0x880d0b830100,0x3080100024800],[0x186544115dd907c,0x10a3d00190f81004,0x51802a4105858030,0x802687209018504a],[0x329feb092bd3038c,0x7b465cde4fd59279,0xb84677a20a505fc2,0xc320087cc52dc83b],[0xc0012001694802,0x204001201b294802,0x200000,0x208000000ac00000],[0x8000012010204982,0x80044520017149c2,0x8000002010884802,0x201005000aa801c0],[0xed346420bf27c863,0x1050c04041e8229,0xc463482080404846,0x311202002e368221],[0x490040100404902d,0x49000a15040e9029,0x1f00001c14449029,0x46020809004a0004],[0x5200215804000000,0x5008b00010400004,0x4048000581204,0x120478d814101200],[0x1e9e0010180200,0x4036000a880000,0x1921758052b0100,0x148805015010040],[0x182a8da080101b8a,0x6fece09a0020404,0x20311200aab00208,0xb0475d805259181],[0x0,0x0,0x0,0x0],[0x11c633474100abd,0x52086d0511282084,0x201002002a200004,0x420c292001402c80],[0x34712000ab010408,0xa1a02060df47ca3b,0x9729906cc444ee73,0x28c012860b830048],[0x6d240ed6ce2c9475,0x9b5211fa6474fbb7,0x70a560019b8b0000,0x850acd744464cdf3],[0xc42bda1841056c71,0x44021a1050240471,0xca829b50163231,0x20f018832b331380],[0xd95219f3746ed9b7,0x2e29998f8a023780,0xab0230fa4e44f833,0x10312000b108020c],[0xba8c012f1bd37b82,0xb8324422ab415c06,0x31000f105f7d83bd,0xb10401a642cb471],[0x1246020c0009204c,0x5207720808c92004,0x4c416486200815c0,0x81021a505c34ca3f],[0xaca980229afa4e02,0x844530204195cfb3,0x1000009003c0,0xaccca0224a66cc33],[0x10a9f00181510a82,0x8a99007a040180e,0x4484480521090c0a,0xe07080200103680],[0x7d12959640ba5b9,0x2c5be0823a281448,0x8cb320a3a0025c4e,0xc14c90705408c833],[0x2766f08a139238c,0x26a5030d8b7327c0,0x490ff8d254b49279,0xbf896dfe50fb035],[0x2abd838bba0231c4,0xd8037ca610a8584e,0x4fbe85dfe5b7b7b5,0xa40168200b114e02],[0xb76cf67cdf05ec37,0x3e77278eaa803580,0x40901201316b000c,0x4189a051443e8231],[0x99a540f7d4beda7b,0x6ea9c48b9beb3444,0xa3bba079fedeea73,0x4c16248221211408],[0x878dcc7d459fee37,0xbcfbedb54beb235,0x2a00268a0a403048,0xc4a6592591c34d8e],[0xe0d230212a524a02,0xcb0bb3fa541cfbb3,0xf40668201a884c42,0xb844bdf4597b3fd],[0xc0e8d82107817c0,0xd620cd2c4049431,0x8341027c4505e833,0xa4b10525ba624dc2],[0x56410d0809c12580,0x904883241961498e,0x54a00001a8820408,0x96f81d2c42c91f5],[0xdb6003fadc8cf9b3,0xd5c400716d5fce7b,0x449840001010404,0xdb0402fa6c6cf83b],[0x8d1ab8f674ecdc3b,0xd33e917cf5f5ebff,0x94441d6445c93b5,0x105a9e0030000048],[0x0,0x0,0x0,0x0],[0x2000,0x0,0x0,0x0],[0x64240c0192c20408,0xe00c9ea312c25808,0x7411758440c25b9,0xf00ba1a2120859c4],[0xea0cc1ab1ac279c2,0x11ab151e58681b9,0xe0e878b01a235c4,0x60010a040a480008],[0x702100e1490190,0x20342400ba680000,0x8064402081014c02,0xa00005205ad86f92],[0x8904041b10210,0x450008220782640,0x8489906040484c12,0x50000020b003c0],[0x98095cf60484d877,0xc8744df2b414dbb7,0xea3240f2be24f83b,0x22000d000a3023c0],[0x3140112482400,0x1251424ca030,0x14680430502200,0x3b50d7e0149230],[0x64e357018a320788,0x404a385440108201,0x38030dd64ba19185,0x4a060218183440e],[0x0,0x0,0x0,0x2000],[0xbb8a92ff4ed6fa73,0x9298802930126e06,0xa80000a20ab05a4e,0x13b21a5df527a031],[0xf5763570c7edcdbb,0xf1d622714767c87f,0x342305c4545a039,0xc230012880806982],[0x95205d64d464cdbb,0x40401704018121c8,0x285e86822b091004,0xc418f12030c04dc6],[0xe260ec2c8a906e42,0x79748154efb597f1,0x20944c053a4a0044,0x1be09159d4aeb1b9],[0x48a20011e10008,0x2659828e2af82640,0xb309f1685e0ce9f2,0x5804744446485b0],[0x4e09be8a00483008,0x2da605c3860691b1,0xc0420111d30208,0x34522c0402880004],[0xd3344978b48ce9b3,0x17253d5c844ca5bd,0xfec013ab0a227d8a,0x291f88d22e149275],[0x83dba57965f7cbb3,0xc4798324a0184fca,0x74aed0059a62040c,0xb25411283a004982],[0x4a60c0580fa0608,0xa2224d289a486982,0x55398950e48485f1,0x2b9176db6e6eb079],[0x6089b0011a3a0248,0x718d80515ea68075,0x9e006d3c5a79079,0x28612b829b111384],[0xfe3251aabaa87d82,0x1798b75964a6a5bd,0x8ed40baf20927fc2,0x5023580081590208],[0x507fd504b11907c8,0x8bcf887b15b1248,0x1301365c55a5a035,0x886c89a280905b86],[0x595882d664449039,0x4d0222d2552d947d,0xe34a917c5e0ce9bf,0x1a10678a21c131c0],[0xcba578fbd406f873,0x6dd022d37fe79431,0x2a0acd8e0b5133c0,0xd4dd962520a24c0e],[0x0,0x0,0x0,0x0],[0x600020c00002404,0x700185d4406a43d,0x400020000000404,0x800188600001008],[0xd9c07dd34416dff3,0x4302705c4464a079,0x600a93000a880184,0x9308c65844d4ea77],[0x201061083a282184,0x28e1238b0a2a31c0,0x88406daa01c17982,0x84988e21311b4e46],[0x7d002096464c9435,0x3b59e59e6654b3b5,0x7800028202001048,0x401610110524f8a],[0x687ada82ab311204,0x18d54f8721031180,0x15e17c51c4068475,0x6308805c4f2da071],[0x1800028200001004,0xc089a8700021404,0x5601300d00020400,0x400a820000000000],[0x5bf992dbe4d6b239,0x22403c0c1af02200,0x40864e0111330208,0xb0ca0de4505b075],[0xadabe6f3cf2fdc7f,0xc5354370e57dcffb,0x40c980010380644,0x5353545875c5a039],[0x6332715cd725a1f1,0x4a114a8e10083008,0xb0e9a52182e24986,0x948c9e25101a4e06],[0x7e40368e0a40344c,0x7da9a5d3cf8795b9,0xe03e8824aa984a02,0x1bc22bdb5517b3f1],[0xa08060200b496842,0xa0f06120bb194bc2,0x20440080e00000,0x8400242001014802],[0x8b545a7a64b4fa3b,0x365526082b09244c,0x19c49b56446691b9,0x2b1000cb1cb2000],[0x4458f0010b007cc,0xfee0f92e9a726f8a,0x2a11650a3ac02180,0x91a48874c406c87f],[0x143fd400a1f90604,0xcc2050a280f85e06,0x431cb15c749ca3f9,0x36e225098b23258c],[0xf008adfc4069435,0x5802908700021004,0x20000088000000c,0xc00088300021408],[0xa20405a903000c,0x94228c00a0804dca,0x192210d2c4a491f1,0x4cc0928329231400],[0xb48727210a634dc6,0xa28507290a7a6b86,0xd69efe2920236c0a,0x68314186aad01380],[0x80a000202082484e,0x300000064802005,0x8d80002064025c43,0x22000000981218c],[0x2c42009005a2200,0xa3a24879ce06e83b,0x5440400001410400,0xb4332020aa384e0a],[0x3add41d92b9793fd,0xd20f5128013103c6,0x80280070916d8077,0x4220580890d80200]]

theorem collB : pairwiseCollisionPlane (fullMask widthB) objPlanes colorPlanes = 0 := by
  decide +kernel

theorem badB : invalidColorsPlane (fullMask widthB) colorPlanes = 0 := by
  decide +kernel

theorem objlenB : objPlanes.length = 89 := by decide +kernel
theorem colorlenB : colorPlanes.length = 89 := by decide +kernel

theorem hmask0 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large0) 0 = true := by
  decide +kernel

theorem hcolor0 : colorLaneAlignmentOK colorPlanes packed0 (fixedCompletionSlots large0).length 0 = true := by
  decide +kernel

theorem semantic0 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 0) (by decide)
    objPlanes colorPlanes large0 packed0
    collB badB objlenB colorlenB hmask0 hcolor0

theorem hmask1 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large1) 1 = true := by
  decide +kernel

theorem hcolor1 : colorLaneAlignmentOK colorPlanes packed1 (fixedCompletionSlots large1).length 1 = true := by
  decide +kernel

theorem semantic1 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large1).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large1).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 1) (by decide)
    objPlanes colorPlanes large1 packed1
    collB badB objlenB colorlenB hmask1 hcolor1

theorem hmask2 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large2) 2 = true := by
  decide +kernel

theorem hcolor2 : colorLaneAlignmentOK colorPlanes packed2 (fixedCompletionSlots large2).length 2 = true := by
  decide +kernel

theorem semantic2 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large2).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large2).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 2) (by decide)
    objPlanes colorPlanes large2 packed2
    collB badB objlenB colorlenB hmask2 hcolor2

theorem hmask3 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large3) 3 = true := by
  decide +kernel

theorem hcolor3 : colorLaneAlignmentOK colorPlanes packed3 (fixedCompletionSlots large3).length 3 = true := by
  decide +kernel

theorem semantic3 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large3).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large3).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 3) (by decide)
    objPlanes colorPlanes large3 packed3
    collB badB objlenB colorlenB hmask3 hcolor3

theorem hmask4 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large4) 4 = true := by
  decide +kernel

theorem hcolor4 : colorLaneAlignmentOK colorPlanes packed4 (fixedCompletionSlots large4).length 4 = true := by
  decide +kernel

theorem semantic4 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large4).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large4).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 4) (by decide)
    objPlanes colorPlanes large4 packed4
    collB badB objlenB colorlenB hmask4 hcolor4

theorem hmask5 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large5) 5 = true := by
  decide +kernel

theorem hcolor5 : colorLaneAlignmentOK colorPlanes packed5 (fixedCompletionSlots large5).length 5 = true := by
  decide +kernel

theorem semantic5 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large5).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large5).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 5) (by decide)
    objPlanes colorPlanes large5 packed5
    collB badB objlenB colorlenB hmask5 hcolor5

theorem hmask6 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large6) 6 = true := by
  decide +kernel

theorem hcolor6 : colorLaneAlignmentOK colorPlanes packed6 (fixedCompletionSlots large6).length 6 = true := by
  decide +kernel

theorem semantic6 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large6).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large6).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 6) (by decide)
    objPlanes colorPlanes large6 packed6
    collB badB objlenB colorlenB hmask6 hcolor6

theorem hmask7 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large7) 7 = true := by
  decide +kernel

theorem hcolor7 : colorLaneAlignmentOK colorPlanes packed7 (fixedCompletionSlots large7).length 7 = true := by
  decide +kernel

theorem semantic7 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large7).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large7).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 7) (by decide)
    objPlanes colorPlanes large7 packed7
    collB badB objlenB colorlenB hmask7 hcolor7

theorem hmask8 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large8) 8 = true := by
  decide +kernel

theorem hcolor8 : colorLaneAlignmentOK colorPlanes packed8 (fixedCompletionSlots large8).length 8 = true := by
  decide +kernel

theorem semantic8 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large8).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large8).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 8) (by decide)
    objPlanes colorPlanes large8 packed8
    collB badB objlenB colorlenB hmask8 hcolor8

theorem hmask9 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large9) 9 = true := by
  decide +kernel

theorem hcolor9 : colorLaneAlignmentOK colorPlanes packed9 (fixedCompletionSlots large9).length 9 = true := by
  decide +kernel

theorem semantic9 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large9).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large9).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 9) (by decide)
    objPlanes colorPlanes large9 packed9
    collB badB objlenB colorlenB hmask9 hcolor9

theorem hmask10 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large10) 10 = true := by
  decide +kernel

theorem hcolor10 : colorLaneAlignmentOK colorPlanes packed10 (fixedCompletionSlots large10).length 10 = true := by
  decide +kernel

theorem semantic10 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large10).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large10).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 10) (by decide)
    objPlanes colorPlanes large10 packed10
    collB badB objlenB colorlenB hmask10 hcolor10

theorem hmask11 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large11) 11 = true := by
  decide +kernel

theorem hcolor11 : colorLaneAlignmentOK colorPlanes packed11 (fixedCompletionSlots large11).length 11 = true := by
  decide +kernel

theorem semantic11 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large11).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large11).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 11) (by decide)
    objPlanes colorPlanes large11 packed11
    collB badB objlenB colorlenB hmask11 hcolor11

theorem hmask12 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large12) 12 = true := by
  decide +kernel

theorem hcolor12 : colorLaneAlignmentOK colorPlanes packed12 (fixedCompletionSlots large12).length 12 = true := by
  decide +kernel

theorem semantic12 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large12).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large12).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 12) (by decide)
    objPlanes colorPlanes large12 packed12
    collB badB objlenB colorlenB hmask12 hcolor12

theorem hmask13 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large13) 13 = true := by
  decide +kernel

theorem hcolor13 : colorLaneAlignmentOK colorPlanes packed13 (fixedCompletionSlots large13).length 13 = true := by
  decide +kernel

theorem semantic13 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large13).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large13).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 13) (by decide)
    objPlanes colorPlanes large13 packed13
    collB badB objlenB colorlenB hmask13 hcolor13

theorem hmask14 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large14) 14 = true := by
  decide +kernel

theorem hcolor14 : colorLaneAlignmentOK colorPlanes packed14 (fixedCompletionSlots large14).length 14 = true := by
  decide +kernel

theorem semantic14 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large14).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large14).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 14) (by decide)
    objPlanes colorPlanes large14 packed14
    collB badB objlenB colorlenB hmask14 hcolor14

theorem hmask15 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large15) 15 = true := by
  decide +kernel

theorem hcolor15 : colorLaneAlignmentOK colorPlanes packed15 (fixedCompletionSlots large15).length 15 = true := by
  decide +kernel

theorem semantic15 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large15).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large15).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 15) (by decide)
    objPlanes colorPlanes large15 packed15
    collB badB objlenB colorlenB hmask15 hcolor15

theorem hmask16 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large16) 16 = true := by
  decide +kernel

theorem hcolor16 : colorLaneAlignmentOK colorPlanes packed16 (fixedCompletionSlots large16).length 16 = true := by
  decide +kernel

theorem semantic16 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large16).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large16).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 16) (by decide)
    objPlanes colorPlanes large16 packed16
    collB badB objlenB colorlenB hmask16 hcolor16

theorem hmask17 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large17) 17 = true := by
  decide +kernel

theorem hcolor17 : colorLaneAlignmentOK colorPlanes packed17 (fixedCompletionSlots large17).length 17 = true := by
  decide +kernel

theorem semantic17 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large17).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large17).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 17) (by decide)
    objPlanes colorPlanes large17 packed17
    collB badB objlenB colorlenB hmask17 hcolor17

theorem hmask18 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large18) 18 = true := by
  decide +kernel

theorem hcolor18 : colorLaneAlignmentOK colorPlanes packed18 (fixedCompletionSlots large18).length 18 = true := by
  decide +kernel

theorem semantic18 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large18).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large18).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 18) (by decide)
    objPlanes colorPlanes large18 packed18
    collB badB objlenB colorlenB hmask18 hcolor18

theorem hmask19 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large19) 19 = true := by
  decide +kernel

theorem hcolor19 : colorLaneAlignmentOK colorPlanes packed19 (fixedCompletionSlots large19).length 19 = true := by
  decide +kernel

theorem semantic19 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large19).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large19).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 19) (by decide)
    objPlanes colorPlanes large19 packed19
    collB badB objlenB colorlenB hmask19 hcolor19

theorem hmask20 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large20) 20 = true := by
  decide +kernel

theorem hcolor20 : colorLaneAlignmentOK colorPlanes packed20 (fixedCompletionSlots large20).length 20 = true := by
  decide +kernel

theorem semantic20 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large20).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large20).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 20) (by decide)
    objPlanes colorPlanes large20 packed20
    collB badB objlenB colorlenB hmask20 hcolor20

theorem hmask21 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large21) 21 = true := by
  decide +kernel

theorem hcolor21 : colorLaneAlignmentOK colorPlanes packed21 (fixedCompletionSlots large21).length 21 = true := by
  decide +kernel

theorem semantic21 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large21).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large21).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 21) (by decide)
    objPlanes colorPlanes large21 packed21
    collB badB objlenB colorlenB hmask21 hcolor21

theorem hmask22 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large22) 22 = true := by
  decide +kernel

theorem hcolor22 : colorLaneAlignmentOK colorPlanes packed22 (fixedCompletionSlots large22).length 22 = true := by
  decide +kernel

theorem semantic22 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large22).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large22).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 22) (by decide)
    objPlanes colorPlanes large22 packed22
    collB badB objlenB colorlenB hmask22 hcolor22

theorem hmask23 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large23) 23 = true := by
  decide +kernel

theorem hcolor23 : colorLaneAlignmentOK colorPlanes packed23 (fixedCompletionSlots large23).length 23 = true := by
  decide +kernel

theorem semantic23 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large23).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large23).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 23) (by decide)
    objPlanes colorPlanes large23 packed23
    collB badB objlenB colorlenB hmask23 hcolor23

theorem hmask24 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large24) 24 = true := by
  decide +kernel

theorem hcolor24 : colorLaneAlignmentOK colorPlanes packed24 (fixedCompletionSlots large24).length 24 = true := by
  decide +kernel

theorem semantic24 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large24).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large24).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 24) (by decide)
    objPlanes colorPlanes large24 packed24
    collB badB objlenB colorlenB hmask24 hcolor24

theorem hmask25 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large25) 25 = true := by
  decide +kernel

theorem hcolor25 : colorLaneAlignmentOK colorPlanes packed25 (fixedCompletionSlots large25).length 25 = true := by
  decide +kernel

theorem semantic25 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large25).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large25).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 25) (by decide)
    objPlanes colorPlanes large25 packed25
    collB badB objlenB colorlenB hmask25 hcolor25

theorem hmask26 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large26) 26 = true := by
  decide +kernel

theorem hcolor26 : colorLaneAlignmentOK colorPlanes packed26 (fixedCompletionSlots large26).length 26 = true := by
  decide +kernel

theorem semantic26 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large26).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large26).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 26) (by decide)
    objPlanes colorPlanes large26 packed26
    collB badB objlenB colorlenB hmask26 hcolor26

theorem hmask27 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large27) 27 = true := by
  decide +kernel

theorem hcolor27 : colorLaneAlignmentOK colorPlanes packed27 (fixedCompletionSlots large27).length 27 = true := by
  decide +kernel

theorem semantic27 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large27).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large27).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 27) (by decide)
    objPlanes colorPlanes large27 packed27
    collB badB objlenB colorlenB hmask27 hcolor27

theorem hmask28 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large28) 28 = true := by
  decide +kernel

theorem hcolor28 : colorLaneAlignmentOK colorPlanes packed28 (fixedCompletionSlots large28).length 28 = true := by
  decide +kernel

theorem semantic28 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large28).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large28).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 28) (by decide)
    objPlanes colorPlanes large28 packed28
    collB badB objlenB colorlenB hmask28 hcolor28

theorem hmask29 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large29) 29 = true := by
  decide +kernel

theorem hcolor29 : colorLaneAlignmentOK colorPlanes packed29 (fixedCompletionSlots large29).length 29 = true := by
  decide +kernel

theorem semantic29 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large29).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large29).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 29) (by decide)
    objPlanes colorPlanes large29 packed29
    collB badB objlenB colorlenB hmask29 hcolor29

theorem hmask30 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large30) 30 = true := by
  decide +kernel

theorem hcolor30 : colorLaneAlignmentOK colorPlanes packed30 (fixedCompletionSlots large30).length 30 = true := by
  decide +kernel

theorem semantic30 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large30).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large30).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 30) (by decide)
    objPlanes colorPlanes large30 packed30
    collB badB objlenB colorlenB hmask30 hcolor30

theorem hmask31 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large31) 31 = true := by
  decide +kernel

theorem hcolor31 : colorLaneAlignmentOK colorPlanes packed31 (fixedCompletionSlots large31).length 31 = true := by
  decide +kernel

theorem semantic31 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large31).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large31).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 31) (by decide)
    objPlanes colorPlanes large31 packed31
    collB badB objlenB colorlenB hmask31 hcolor31

theorem hmask32 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large32) 32 = true := by
  decide +kernel

theorem hcolor32 : colorLaneAlignmentOK colorPlanes packed32 (fixedCompletionSlots large32).length 32 = true := by
  decide +kernel

theorem semantic32 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large32).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large32).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 32) (by decide)
    objPlanes colorPlanes large32 packed32
    collB badB objlenB colorlenB hmask32 hcolor32

theorem hmask33 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large33) 33 = true := by
  decide +kernel

theorem hcolor33 : colorLaneAlignmentOK colorPlanes packed33 (fixedCompletionSlots large33).length 33 = true := by
  decide +kernel

theorem semantic33 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large33).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large33).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 33) (by decide)
    objPlanes colorPlanes large33 packed33
    collB badB objlenB colorlenB hmask33 hcolor33

theorem hmask34 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large34) 34 = true := by
  decide +kernel

theorem hcolor34 : colorLaneAlignmentOK colorPlanes packed34 (fixedCompletionSlots large34).length 34 = true := by
  decide +kernel

theorem semantic34 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large34).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large34).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 34) (by decide)
    objPlanes colorPlanes large34 packed34
    collB badB objlenB colorlenB hmask34 hcolor34

theorem hmask35 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large35) 35 = true := by
  decide +kernel

theorem hcolor35 : colorLaneAlignmentOK colorPlanes packed35 (fixedCompletionSlots large35).length 35 = true := by
  decide +kernel

theorem semantic35 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large35).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large35).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 35) (by decide)
    objPlanes colorPlanes large35 packed35
    collB badB objlenB colorlenB hmask35 hcolor35

theorem hmask36 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large36) 36 = true := by
  decide +kernel

theorem hcolor36 : colorLaneAlignmentOK colorPlanes packed36 (fixedCompletionSlots large36).length 36 = true := by
  decide +kernel

theorem semantic36 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large36).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large36).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 36) (by decide)
    objPlanes colorPlanes large36 packed36
    collB badB objlenB colorlenB hmask36 hcolor36

theorem hmask37 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large37) 37 = true := by
  decide +kernel

theorem hcolor37 : colorLaneAlignmentOK colorPlanes packed37 (fixedCompletionSlots large37).length 37 = true := by
  decide +kernel

theorem semantic37 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large37).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large37).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 37) (by decide)
    objPlanes colorPlanes large37 packed37
    collB badB objlenB colorlenB hmask37 hcolor37

theorem hmask38 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large38) 38 = true := by
  decide +kernel

theorem hcolor38 : colorLaneAlignmentOK colorPlanes packed38 (fixedCompletionSlots large38).length 38 = true := by
  decide +kernel

theorem semantic38 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large38).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large38).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 38) (by decide)
    objPlanes colorPlanes large38 packed38
    collB badB objlenB colorlenB hmask38 hcolor38

theorem hmask39 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large39) 39 = true := by
  decide +kernel

theorem hcolor39 : colorLaneAlignmentOK colorPlanes packed39 (fixedCompletionSlots large39).length 39 = true := by
  decide +kernel

theorem semantic39 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large39).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large39).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 39) (by decide)
    objPlanes colorPlanes large39 packed39
    collB badB objlenB colorlenB hmask39 hcolor39

theorem hmask40 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large40) 40 = true := by
  decide +kernel

theorem hcolor40 : colorLaneAlignmentOK colorPlanes packed40 (fixedCompletionSlots large40).length 40 = true := by
  decide +kernel

theorem semantic40 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large40).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large40).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 40) (by decide)
    objPlanes colorPlanes large40 packed40
    collB badB objlenB colorlenB hmask40 hcolor40

theorem hmask41 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large41) 41 = true := by
  decide +kernel

theorem hcolor41 : colorLaneAlignmentOK colorPlanes packed41 (fixedCompletionSlots large41).length 41 = true := by
  decide +kernel

theorem semantic41 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large41).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large41).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 41) (by decide)
    objPlanes colorPlanes large41 packed41
    collB badB objlenB colorlenB hmask41 hcolor41

theorem hmask42 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large42) 42 = true := by
  decide +kernel

theorem hcolor42 : colorLaneAlignmentOK colorPlanes packed42 (fixedCompletionSlots large42).length 42 = true := by
  decide +kernel

theorem semantic42 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large42).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large42).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 42) (by decide)
    objPlanes colorPlanes large42 packed42
    collB badB objlenB colorlenB hmask42 hcolor42

theorem hmask43 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large43) 43 = true := by
  decide +kernel

theorem hcolor43 : colorLaneAlignmentOK colorPlanes packed43 (fixedCompletionSlots large43).length 43 = true := by
  decide +kernel

theorem semantic43 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large43).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large43).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 43) (by decide)
    objPlanes colorPlanes large43 packed43
    collB badB objlenB colorlenB hmask43 hcolor43

theorem hmask44 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large44) 44 = true := by
  decide +kernel

theorem hcolor44 : colorLaneAlignmentOK colorPlanes packed44 (fixedCompletionSlots large44).length 44 = true := by
  decide +kernel

theorem semantic44 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large44).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large44).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 44) (by decide)
    objPlanes colorPlanes large44 packed44
    collB badB objlenB colorlenB hmask44 hcolor44

theorem hmask45 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large45) 45 = true := by
  decide +kernel

theorem hcolor45 : colorLaneAlignmentOK colorPlanes packed45 (fixedCompletionSlots large45).length 45 = true := by
  decide +kernel

theorem semantic45 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large45).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large45).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 45) (by decide)
    objPlanes colorPlanes large45 packed45
    collB badB objlenB colorlenB hmask45 hcolor45

theorem hmask46 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large46) 46 = true := by
  decide +kernel

theorem hcolor46 : colorLaneAlignmentOK colorPlanes packed46 (fixedCompletionSlots large46).length 46 = true := by
  decide +kernel

theorem semantic46 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large46).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large46).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 46) (by decide)
    objPlanes colorPlanes large46 packed46
    collB badB objlenB colorlenB hmask46 hcolor46

theorem hmask47 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large47) 47 = true := by
  decide +kernel

theorem hcolor47 : colorLaneAlignmentOK colorPlanes packed47 (fixedCompletionSlots large47).length 47 = true := by
  decide +kernel

theorem semantic47 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large47).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large47).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 47) (by decide)
    objPlanes colorPlanes large47 packed47
    collB badB objlenB colorlenB hmask47 hcolor47

theorem hmask48 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large48) 48 = true := by
  decide +kernel

theorem hcolor48 : colorLaneAlignmentOK colorPlanes packed48 (fixedCompletionSlots large48).length 48 = true := by
  decide +kernel

theorem semantic48 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large48).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large48).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 48) (by decide)
    objPlanes colorPlanes large48 packed48
    collB badB objlenB colorlenB hmask48 hcolor48

theorem hmask49 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large49) 49 = true := by
  decide +kernel

theorem hcolor49 : colorLaneAlignmentOK colorPlanes packed49 (fixedCompletionSlots large49).length 49 = true := by
  decide +kernel

theorem semantic49 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large49).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large49).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 49) (by decide)
    objPlanes colorPlanes large49 packed49
    collB badB objlenB colorlenB hmask49 hcolor49

theorem hmask50 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large50) 50 = true := by
  decide +kernel

theorem hcolor50 : colorLaneAlignmentOK colorPlanes packed50 (fixedCompletionSlots large50).length 50 = true := by
  decide +kernel

theorem semantic50 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large50).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large50).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 50) (by decide)
    objPlanes colorPlanes large50 packed50
    collB badB objlenB colorlenB hmask50 hcolor50

theorem hmask51 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large51) 51 = true := by
  decide +kernel

theorem hcolor51 : colorLaneAlignmentOK colorPlanes packed51 (fixedCompletionSlots large51).length 51 = true := by
  decide +kernel

theorem semantic51 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large51).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large51).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 51) (by decide)
    objPlanes colorPlanes large51 packed51
    collB badB objlenB colorlenB hmask51 hcolor51

theorem hmask52 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large52) 52 = true := by
  decide +kernel

theorem hcolor52 : colorLaneAlignmentOK colorPlanes packed52 (fixedCompletionSlots large52).length 52 = true := by
  decide +kernel

theorem semantic52 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large52).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large52).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 52) (by decide)
    objPlanes colorPlanes large52 packed52
    collB badB objlenB colorlenB hmask52 hcolor52

theorem hmask53 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large53) 53 = true := by
  decide +kernel

theorem hcolor53 : colorLaneAlignmentOK colorPlanes packed53 (fixedCompletionSlots large53).length 53 = true := by
  decide +kernel

theorem semantic53 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large53).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large53).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 53) (by decide)
    objPlanes colorPlanes large53 packed53
    collB badB objlenB colorlenB hmask53 hcolor53

theorem hmask54 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large54) 54 = true := by
  decide +kernel

theorem hcolor54 : colorLaneAlignmentOK colorPlanes packed54 (fixedCompletionSlots large54).length 54 = true := by
  decide +kernel

theorem semantic54 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large54).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large54).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 54) (by decide)
    objPlanes colorPlanes large54 packed54
    collB badB objlenB colorlenB hmask54 hcolor54

theorem hmask55 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large55) 55 = true := by
  decide +kernel

theorem hcolor55 : colorLaneAlignmentOK colorPlanes packed55 (fixedCompletionSlots large55).length 55 = true := by
  decide +kernel

theorem semantic55 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large55).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large55).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 55) (by decide)
    objPlanes colorPlanes large55 packed55
    collB badB objlenB colorlenB hmask55 hcolor55

theorem hmask56 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large56) 56 = true := by
  decide +kernel

theorem hcolor56 : colorLaneAlignmentOK colorPlanes packed56 (fixedCompletionSlots large56).length 56 = true := by
  decide +kernel

theorem semantic56 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large56).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large56).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 56) (by decide)
    objPlanes colorPlanes large56 packed56
    collB badB objlenB colorlenB hmask56 hcolor56

theorem hmask57 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large57) 57 = true := by
  decide +kernel

theorem hcolor57 : colorLaneAlignmentOK colorPlanes packed57 (fixedCompletionSlots large57).length 57 = true := by
  decide +kernel

theorem semantic57 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large57).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large57).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 57) (by decide)
    objPlanes colorPlanes large57 packed57
    collB badB objlenB colorlenB hmask57 hcolor57

theorem hmask58 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large58) 58 = true := by
  decide +kernel

theorem hcolor58 : colorLaneAlignmentOK colorPlanes packed58 (fixedCompletionSlots large58).length 58 = true := by
  decide +kernel

theorem semantic58 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large58).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large58).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 58) (by decide)
    objPlanes colorPlanes large58 packed58
    collB badB objlenB colorlenB hmask58 hcolor58

theorem hmask59 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large59) 59 = true := by
  decide +kernel

theorem hcolor59 : colorLaneAlignmentOK colorPlanes packed59 (fixedCompletionSlots large59).length 59 = true := by
  decide +kernel

theorem semantic59 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large59).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large59).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 59) (by decide)
    objPlanes colorPlanes large59 packed59
    collB badB objlenB colorlenB hmask59 hcolor59

theorem hmask60 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large60) 60 = true := by
  decide +kernel

theorem hcolor60 : colorLaneAlignmentOK colorPlanes packed60 (fixedCompletionSlots large60).length 60 = true := by
  decide +kernel

theorem semantic60 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large60).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large60).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 60) (by decide)
    objPlanes colorPlanes large60 packed60
    collB badB objlenB colorlenB hmask60 hcolor60

theorem hmask61 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large61) 61 = true := by
  decide +kernel

theorem hcolor61 : colorLaneAlignmentOK colorPlanes packed61 (fixedCompletionSlots large61).length 61 = true := by
  decide +kernel

theorem semantic61 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large61).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large61).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 61) (by decide)
    objPlanes colorPlanes large61 packed61
    collB badB objlenB colorlenB hmask61 hcolor61

theorem hmask62 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large62) 62 = true := by
  decide +kernel

theorem hcolor62 : colorLaneAlignmentOK colorPlanes packed62 (fixedCompletionSlots large62).length 62 = true := by
  decide +kernel

theorem semantic62 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large62).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large62).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 62) (by decide)
    objPlanes colorPlanes large62 packed62
    collB badB objlenB colorlenB hmask62 hcolor62

theorem hmask63 : maskLaneAlignmentOK objPlanes (fixedCompletionSlots large63) 63 = true := by
  decide +kernel

theorem hcolor63 : colorLaneAlignmentOK colorPlanes packed63 (fixedCompletionSlots large63).length 63 = true := by
  decide +kernel

theorem semantic63 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large63).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large63).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := widthB) (lane := 63) (by decide)
    objPlanes colorPlanes large63 packed63
    collB badB objlenB colorlenB hmask63 hcolor63

#print axioms semantic0
#print axioms semantic63

end BPRealBatch64
