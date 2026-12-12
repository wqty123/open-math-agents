import BitplaneFixedColoringReflection

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace BPRealBatch32

open BitplaneFixedColoringReflection E19Split E19AtomicMask BitplaneCompare4

def widthB : Nat := 32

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

def objPlanes : List (List Nat) := [[0xffffffff,0xffffffff,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x2000,0x0,0x0,0xffffffff,0xffffffff,0xffffdfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x641637bd,0x98002,0x0,0x20118202,0x80180,0x2000,0xfffeffff,0xdfe75c7d,0x9be04840,0x0,0x0,0x0,0x0],[0xcba0ee50,0x100000,0x0,0x8406102d,0x100200,0x0,0x20098182,0x2019a382,0x640f35bf,0xdfe65c7d,0x1be04840,0x10400000,0x0],[0x70472db3,0x86a0504c,0x0,0x59c0c440,0x221805,0x0,0x8d100208,0x100200,0x108200,0xa209a182,0x640f35bf,0xbac4870,0x10400000],[0xe008f4ff,0x1c60100,0x2000000,0x42f09ff,0x68000400,0x0,0x90e10000,0x28000000,0x1000,0x11100200,0x82108200,0xee33ff8f,0x55cc6870],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0xfa7d900,0x0,0x0,0xfa7d900,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x9ffdd07e,0x0,0x0,0x0,0x9ffdd07e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0xffffdfff,0x0,0x0,0x0,0x0,0xffffdfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x1be94842,0x0,0x0,0x0,0x0,0x0,0x1be94842,0x0,0x0,0x0,0x0,0x0,0x0],[0x9bf949c2,0x0,0x0,0x0,0x0,0x0,0x0,0x9bf949c2,0x0,0x0,0x0,0x0,0x0],[0xbfffcbef,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbfffcbef,0x0,0x0,0x0,0x0],[0x145e922d,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x145e922d,0x0,0x0,0x0],[0x1458120c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1458120c,0x0,0x0],[0x1ffb0340,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ffb0340,0x0],[0xafb79f8f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xafb79f8f],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xff783ebd,0x0,0xff783ebd,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xffc7effb,0x0,0x0,0xffc7effb,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x7b377ff5,0x0,0x0,0x0,0x0,0x7b377ff5,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0xffeeffff,0x0,0x0,0x0,0x0,0x0,0xffeeffff,0x0,0x0,0x0,0x0,0x0],[0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0],[0x0,0x7cffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7cffffff,0x0,0x0,0x0],[0x0,0xfbffeff3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfbffeff3,0x0,0x0],[0x0,0xfd5dbebf,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfd5dbebf,0x0],[0x0,0xfe3bffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfe3bffff],[0x0,0x0,0xffffffff,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffff,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffff,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0],[0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0],[0x0,0x0,0xfdffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfdffffff,0x0,0x0],[0x0,0x0,0xfdffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xfdffffff,0x0],[0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x2000,0x0,0x2000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xd6ce7dfd,0x0,0x0,0xd6ce7dfd,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xfffeffff,0x0,0x0,0x0,0xfffeffff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0xfbf96fd2,0x0,0x0,0x0,0x0,0xfbf96fd2,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x7bf96fd2,0x0,0x0,0x0,0x0,0x0,0x7bf96fd2,0x0,0x0,0x0],[0x0,0x0,0x0,0xbffffbff,0x0,0x0,0x0,0x0,0x0,0x0,0xbffffbff,0x0,0x0],[0x0,0x0,0x0,0xf25cb630,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf25cb630,0x0],[0x0,0x0,0x0,0xebb3f78f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xebb3f78f],[0x0,0x0,0x0,0x0,0x2000,0x2000,0x0,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xfff7fe7f,0x0,0xfff7fe7f,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xd7effdff,0x0,0x0,0xd7effdff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0xfffdeffa,0x0,0x0,0x0,0x0,0x0,0xfffdeffa,0x0,0x0],[0x0,0x0,0x0,0x0,0x97dff3ff,0x0,0x0,0x0,0x0,0x0,0x0,0x97dff3ff,0x0],[0x0,0x0,0x0,0x0,0xbfffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbfffffff],[0x0,0x0,0x0,0x0,0x0,0xffffdfff,0xffffdfff,0x0,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0],[0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x2000,0x2000,0x0,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x4406b43d,0x0,0x4406b43d,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x6fffffff,0x0,0x0,0x6fffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x7bfffff7,0x0,0x0,0x0,0x7bfffff7,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x76deffff,0x0,0x0,0x0,0x0,0x76deffff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0xef3fffff,0x0,0x0,0x0,0x0,0x0,0xef3fffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4406943d,0x4406943d,0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0xffffffff,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0xffffffff,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xd7ffffff,0x0,0x0,0x0,0xd7ffffff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0x0,0xffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbbf96bc2,0xbbf96bc2,0x0,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0xffffffff,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffefff,0x0,0x0,0xffffefff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc406943d,0xc406943d,0x0,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xeda7fdff,0x0,0xeda7fdff,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xeeffffff,0x0,0x0,0xeeffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x6da37dcf,0x6da37dcf,0x0],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xffffffff,0x0,0xffffffff],[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xbbff97ff,0xbbff97ff]]

def colorPlanes : List (List Nat) := [[0x2ae491c8,0xe44201b9,0x90326b86,0x10c02004],[0x1197fc6,0x1096c06,0xa0580208,0x1e46840c],[0x30002588,0x749d4ff7,0xe515d871,0x682404],[0xde6c03b5,0xf594d83b,0x2b0bf84e,0x900640],[0x782ee5fd,0x5de39443,0xfa3b220a,0x86c44070],[0xdfbee703,0xb832d40,0x54100e80,0xa286a13b],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0x0,0x0,0x0,0x0],[0xa05800,0xa205900,0xb830100,0x24800],[0x15dd907c,0x90f81004,0x5858030,0x9018504a],[0x2bd3038c,0x4fd59279,0xa505fc2,0xc52dc83b],[0x1694802,0x1b294802,0x200000,0xac00000],[0x10204982,0x17149c2,0x10884802,0xaa801c0],[0xbf27c863,0x41e8229,0x80404846,0x2e368221],[0x404902d,0x40e9029,0x14449029,0x4a0004],[0x4000000,0x10400004,0x581204,0x14101200],[0x10180200,0xa880000,0x52b0100,0x15010040],[0x80101b8a,0xa0020404,0xaab00208,0x5259181],[0x0,0x0,0x0,0x0],[0x74100abd,0x11282084,0x2a200004,0x1402c80],[0xab010408,0xdf47ca3b,0xc444ee73,0xb830048],[0xce2c9475,0x6474fbb7,0x9b8b0000,0x4464cdf3],[0x41056c71,0x50240471,0x50163231,0x2b331380],[0x746ed9b7,0x8a023780,0x4e44f833,0xb108020c],[0x1bd37b82,0xab415c06,0x5f7d83bd,0x642cb471],[0x9204c,0x8c92004,0x200815c0,0x5c34ca3f],[0x9afa4e02,0x4195cfb3,0x9003c0,0x4a66cc33],[0x81510a82,0xa040180e,0x21090c0a,0x103680],[0x640ba5b9,0x3a281448,0xa0025c4e,0x5408c833],[0xa139238c,0x8b7327c0,0x54b49279,0xe50fb035],[0xba0231c4,0x10a8584e,0xe5b7b7b5,0xb114e02],[0xdf05ec37,0xaa803580,0x316b000c,0x443e8231],[0xd4beda7b,0x9beb3444,0xfedeea73,0x21211408],[0x459fee37,0x54beb235,0xa403048,0x91c34d8e],[0x2a524a02,0x541cfbb3,0x1a884c42,0x4597b3fd],[0x107817c0,0xc4049431,0x4505e833,0xba624dc2],[0x9c12580,0x1961498e,0xa8820408,0xc42c91f5],[0xdc8cf9b3,0x6d5fce7b,0x1010404,0x6c6cf83b],[0x74ecdc3b,0xf5f5ebff,0x445c93b5,0x30000048],[0x0,0x0,0x0,0x0],[0x2000,0x0,0x0,0x0],[0x92c20408,0x12c25808,0x440c25b9,0x120859c4],[0x1ac279c2,0xe58681b9,0x1a235c4,0xa480008],[0xe1490190,0xba680000,0x81014c02,0x5ad86f92],[0x41b10210,0x20782640,0x40484c12,0x20b003c0],[0x484d877,0xb414dbb7,0xbe24f83b,0xa3023c0],[0x12482400,0x424ca030,0x30502200,0xe0149230],[0x8a320788,0x40108201,0x4ba19185,0x8183440e],[0x0,0x0,0x0,0x2000],[0x4ed6fa73,0x30126e06,0xab05a4e,0xf527a031],[0xc7edcdbb,0x4767c87f,0x4545a039,0x80806982],[0xd464cdbb,0x18121c8,0x2b091004,0x30c04dc6],[0x8a906e42,0xefb597f1,0x3a4a0044,0xd4aeb1b9],[0x11e10008,0x2af82640,0x5e0ce9f2,0x446485b0],[0x483008,0x860691b1,0x11d30208,0x2880004],[0xb48ce9b3,0x844ca5bd,0xa227d8a,0x2e149275],[0x65f7cbb3,0xa0184fca,0x9a62040c,0x3a004982],[0x80fa0608,0x9a486982,0xe48485f1,0x6e6eb079],[0x1a3a0248,0x5ea68075,0xc5a79079,0x9b111384],[0xbaa87d82,0x64a6a5bd,0x20927fc2,0x81590208],[0xb11907c8,0xb15b1248,0x55a5a035,0x80905b86],[0x64449039,0x552d947d,0x5e0ce9bf,0x21c131c0],[0xd406f873,0x7fe79431,0xb5133c0,0x20a24c0e],[0x0,0x0,0x0,0x0],[0x2404,0x4406a43d,0x404,0x1008],[0x4416dff3,0x4464a079,0xa880184,0x44d4ea77],[0x3a282184,0xa2a31c0,0x1c17982,0x311b4e46],[0x464c9435,0x6654b3b5,0x2001048,0x10524f8a],[0xab311204,0x21031180,0xc4068475,0x4f2da071],[0x1004,0x21404,0x20400,0x0],[0xe4d6b239,0x1af02200,0x11330208,0x4505b075],[0xcf2fdc7f,0xe57dcffb,0x10380644,0x75c5a039],[0xd725a1f1,0x10083008,0x82e24986,0x101a4e06],[0xa40344c,0xcf8795b9,0xaa984a02,0x5517b3f1],[0xb496842,0xbb194bc2,0x80e00000,0x1014802],[0x64b4fa3b,0x2b09244c,0x446691b9,0xb1cb2000],[0x10b007cc,0x9a726f8a,0x3ac02180,0xc406c87f],[0xa1f90604,0x80f85e06,0x749ca3f9,0x8b23258c],[0xc4069435,0x21004,0x8000000c,0x21408],[0xa903000c,0xa0804dca,0xc4a491f1,0x29231400],[0xa634dc6,0xa7a6b86,0x20236c0a,0xaad01380],[0x2082484e,0x64802005,0x64025c43,0x981218c],[0x5a2200,0xce06e83b,0x1410400,0xaa384e0a],[0x2b9793fd,0x13103c6,0x916d8077,0x90d80200]]

theorem collB : pairwiseCollisionPlane (fullMask widthB) objPlanes colorPlanes = 0 := by
  decide +kernel

theorem badB : invalidColorsPlane (fullMask widthB) colorPlanes = 0 := by
  decide +kernel

theorem objlenB : objPlanes.length = 89 := by
  decide +kernel

theorem colorlenB : colorPlanes.length = 89 := by
  decide +kernel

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

#print axioms semantic0
#print axioms semantic31

end BPRealBatch32
